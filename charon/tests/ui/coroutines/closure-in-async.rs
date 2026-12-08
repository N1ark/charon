//@ known-failure
//@ charon-args=--mir elaborated
async fn foo() {
    let _c = || ();
}
