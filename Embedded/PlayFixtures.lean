/-! Fixtures used only by the editor play/smoke tests.
Keep the corresponding Lake `playFixtureFiles` list in sync. -/

namespace Progred.Embedded

def observatory : String := include_str "../examples/observatory.gid"
def printShop : String := include_str "../examples/print-shop.gid"

end Progred.Embedded
