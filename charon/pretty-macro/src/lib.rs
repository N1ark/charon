//! The `pretty!` macro of charon's pretty-printer.
use proc_macro::TokenStream;
use proc_macro2::{Ident, Span, TokenStream as TokenStream2};
use quote::quote;
use syn::parse::{Parse, ParseStream, Parser};
use syn::punctuated::Punctuated;
use syn::{Expr, Pat, Stmt, Token, braced, token};

/// An argument of `pretty!`.
enum Item {
    /// A value, printed with its `Pretty` impl.
    Value(Expr),
    /// `seq join with sep`: the elements of a sequence, separated by `sep`.
    Join(Expr, Box<Expr>),
    /// `if cond { items } else { items }`, where the `else` branch is optional.
    If(Expr, Vec<Item>, Vec<Item>),
    /// `for pat in seq join with sep { lets; items }`: the items for each element of `seq`,
    /// separated by `sep`, where `join with sep` is optional. The `let` statements bind values for
    /// the items.
    For(Box<For>),
    /// `nl`: a new line, at the indentation of the context.
    Newline,
    /// `indent { items }`: the items with one more level of indentation, then a new line.
    Indent(Vec<Item>),
}

struct For {
    pat: Pat,
    seq: Expr,
    sep: Option<Expr>,
    lets: Vec<Stmt>,
    items: Vec<Item>,
}

fn parse_items(input: ParseStream) -> syn::Result<Vec<Item>> {
    Ok(Punctuated::<Item, Token![,]>::parse_terminated(input)?
        .into_iter()
        .collect())
}

impl Parse for Item {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        if input.peek(Token![if]) {
            input.parse::<Token![if]>()?;
            let cond = Expr::parse_without_eager_brace(input)?;
            let then_items;
            braced!(then_items in input);
            let then_items = parse_items(&then_items)?;
            let else_items = if input.parse::<Option<Token![else]>>()?.is_none() {
                vec![]
            } else if input.peek(Token![if]) {
                vec![input.parse()?]
            } else {
                let else_items;
                braced!(else_items in input);
                parse_items(&else_items)?
            };
            return Ok(Item::If(cond, then_items, else_items));
        }
        if input.peek(Token![for]) {
            input.parse::<Token![for]>()?;
            let pat: Pat = input.parse()?;
            input.parse::<Token![in]>()?;
            let seq = Expr::parse_without_eager_brace(input)?;
            let sep = if input.peek(syn::Ident) {
                parse_join_with(input)?;
                Some(Expr::parse_without_eager_brace(input)?)
            } else {
                None
            };
            let body;
            braced!(body in input);
            let mut lets = vec![];
            while body.peek(Token![let]) {
                lets.push(body.parse()?);
            }
            let items = parse_items(&body)?;
            return Ok(Item::For(Box::new(For {
                pat,
                seq,
                sep,
                lets,
                items,
            })));
        }
        if input.peek(syn::Ident) {
            let fork = input.fork();
            let ident: Ident = fork.parse()?;
            if ident == "nl" && (fork.is_empty() || fork.peek(Token![,])) {
                input.parse::<Ident>()?;
                return Ok(Item::Newline);
            }
            if ident == "indent" && fork.peek(token::Brace) {
                input.parse::<Ident>()?;
                let body;
                braced!(body in input);
                return Ok(Item::Indent(parse_items(&body)?));
            }
        }
        let expr = input.parse()?;
        if input.peek(syn::Ident) {
            parse_join_with(input)?;
            Ok(Item::Join(expr, Box::new(input.parse()?)))
        } else {
            Ok(Item::Value(expr))
        }
    }
}

fn parse_join_with(input: ParseStream) -> syn::Result<()> {
    let join: Ident = input.parse()?;
    let with: Ident = input.parse()?;
    if join != "join" || with != "with" {
        return Err(syn::Error::new(join.span(), "expected `join with`"));
    }
    Ok(())
}

/// The writes of the items into the context `c`.
fn expand(c: &Ident, items: &[Item]) -> TokenStream2 {
    let writes = items.iter().map(|item| match item {
        Item::Value(value) => quote!((#value).pretty(#c);),
        Item::Join(seq, sep) => quote!(#c.list(#sep, #seq);),
        Item::If(cond, then_items, else_items) => {
            let then_writes = expand(c, then_items);
            let else_writes = expand(c, else_items);
            quote!(if #cond #then_writes else #else_writes)
        }
        Item::For(f) => {
            let For {
                pat,
                seq,
                sep,
                lets,
                items,
            } = &**f;
            let sep = match sep {
                Some(sep) => quote!(#sep),
                None => quote!(""),
            };
            let writes = expand(c, items);
            quote!(#c.join_with(#seq, #sep, |#c, #pat| { #(#lets)* #writes });)
        }
        Item::Newline => quote!(#c.newline();),
        Item::Indent(items) => {
            let writes = expand(c, items);
            quote!({ let #c = &mut #c.increase_indent(); #writes } #c.newline();)
        }
    });
    quote!({ #(#writes)* })
}

/// `pretty! { a, b, ... }` prints `a`, `b`, ... in the context `c` of the caller, which holds the
/// output. An argument `seq join with sep` prints the elements of `seq`, separated by `sep`; an
/// argument `if cond { a, b, ... } else { ... }` prints the arguments of the branch that `cond`
/// selects; an argument `for x in seq join with sep { a, b, ... }` prints the arguments for each
/// element `x` of `seq`, separated by `sep`, where `join with sep` is optional and the arguments
/// can be preceded by `let` statements; the argument `nl` starts a new line at the indentation of
/// `c`, and `indent { a, b, ... }` prints its arguments with one more level of indentation, then
/// starts a new line.
#[proc_macro]
pub fn pretty(input: TokenStream) -> TokenStream {
    match parse_items.parse(input) {
        Ok(items) => expand(&Ident::new("c", Span::call_site()), &items).into(),
        Err(err) => err.to_compile_error().into(),
    }
}
