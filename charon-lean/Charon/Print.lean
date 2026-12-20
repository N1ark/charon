import Charon.Generated.Print

/-! The pretty-printer. Its output matches `charon pretty-print`. -/

namespace Charon

/-- Pretty-prints the whole crate. -/
def TranslatedCrate.toPrettyString (krate : TranslatedCrate) : String :=
  match (Print.TranslatedCrate_pretty krate { krate := some krate } ()).run "" with
  | .ok _ out => out
  | .error e out => out ++ s!"\n<error: {e}>"

end Charon
