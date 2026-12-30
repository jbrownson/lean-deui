import Progred.Kinds
import Progred.LeanData

/-!
The library every document can refer to: names for the vocabulary's cells,
the kinds with their fields in order, the booleans, and the functions Lean
supplies, each with its parameters as cells of its own, since a call labels
its arguments by them.
-/

namespace Progred.Builtin

open Progred

/-- A function Lean supplies: its cell, name, parameters, and the symbol it
is written with between two arguments, if it has one. What it means is in
`Progred/Skinny.lean`. -/
structure Function where
  id : CellId
  name : String
  params : List (CellId × String)
  symbol : Option String := none

/-! The layout functions' cells: a projection is written with them, and a
layout is read by them. -/
namespace Layout
def row := cell! "87d4e055430f84ab00140f2934f1d77f"
def rowChildren := cell! "d23374931e8a0492a265f0a872b515a8"
def column := cell! "2e90a071a682ebdd84ed6593b81538a8"
def columnChildren := cell! "d887d8d49571e6040a69e35e0e27fd0d"
def indent := cell! "c0e58ffb89f6e2713e40bff7475e8b73"
def indentChild := cell! "402c8c7f1c0d1e103ab3044a7ae93729"
def either := cell! "e24ae9b61d89db4f2b470dfcf317ffd2"
def eitherChildren := cell! "c070b8abdd234f8729e424cd01030ef0"
def words := cell! "fa6f68b37b42c5e9ed2fd9a7dbb91bc3"
def wordsContent := cell! "a8c7d9ed588d9a78dc2293c3d0e57052"
def heading := cell! "ea0a7389398136bdb609fd2c5e30a479"
def headingLevel := cell! "61078fa844949a652fe77d2d1fe5e7da"
def headingContent := cell! "067df355d657ec8524ea395e8f255b9b"
def faint := cell! "709f8d0e2fbed1e7c95b11adcbebbae3"
def faintContent := cell! "c5888843bed3e0f22edda8c069dee4e5"
def part := cell! "649d359c0bed68672c1f858fcbead6e6"
def partField := cell! "3fc73f4c701f738a54d287f7c68c5c76"
def field := cell! "bb9223322426dfef9326bdb5338de48f"
def fieldOf := cell! "9881f391f8fa5680968816745943b9b1"
def fieldLabel := cell! "36fb69343d13af3580e93157be400755"
def center := cell! "a9016bf059e1aef00f7c15722fb2ba74"
def centerChild := cell! "011695f085d240bcfb22832ea635b2b3"
def rule := cell! "d07813e66557cd2e72254322d2930ba5"
def pad := cell! "04731b1a2994c245ed073df157fe27bb"
def padAmount := cell! "8149756f2e2ebbab4f242074e6eeca54"
def padChild := cell! "80cea4ab182d432a26d6dc6ad31c9533"
def border := cell! "306349a54026143f1a60fb665f5dffe1"
def borderChild := cell! "0412e3a3d9c9bb6740038768599b3afa"
def panes := cell! "8391aa63f7d76acec1091d8ecee5680c"
def panesLeft := cell! "3af8295bba8d579230456daa1097a516"
def panesRight := cell! "4e409906f09257a1670ce3d07ad9b58e"
def drawing := cell! "a10000014026143f1a60fb665f5d0001"
def drawingWidth := cell! "a10000024026143f1a60fb665f5d0002"
def drawingHeight := cell! "a10000034026143f1a60fb665f5d0003"
def drawingShapes := cell! "a10000044026143f1a60fb665f5d0004"
def line := cell! "a10000054026143f1a60fb665f5d0005"
def lineX1 := cell! "a10000064026143f1a60fb665f5d0006"
def lineY1 := cell! "a10000074026143f1a60fb665f5d0007"
def lineX2 := cell! "a10000084026143f1a60fb665f5d0008"
def lineY2 := cell! "a10000094026143f1a60fb665f5d0009"
def lineThick := cell! "a100000a4026143f1a60fb665f5d000a"
def lineColor := cell! "a100000b4026143f1a60fb665f5d000b"
def circle := cell! "a100000c4026143f1a60fb665f5d000c"
def circleX := cell! "a100000d4026143f1a60fb665f5d000d"
def circleY := cell! "a100000e4026143f1a60fb665f5d000e"
def circleRadius := cell! "a100000f4026143f1a60fb665f5d000f"
def circleColor := cell! "a10000104026143f1a60fb665f5d0010"
def rect := cell! "a10000114026143f1a60fb665f5d0011"
def rectX := cell! "a10000124026143f1a60fb665f5d0012"
def rectY := cell! "a10000134026143f1a60fb665f5d0013"
def rectW := cell! "a10000144026143f1a60fb665f5d0014"
def rectH := cell! "a10000154026143f1a60fb665f5d0015"
def rectColor := cell! "a10000164026143f1a60fb665f5d0016"
def point := cell! "a10000174026143f1a60fb665f5d0017"
def pointX := cell! "a10000184026143f1a60fb665f5d0018"
def pointY := cell! "a10000194026143f1a60fb665f5d0019"
def polygon := cell! "a100001a4026143f1a60fb665f5d001a"
def polygonPoints := cell! "a100001b4026143f1a60fb665f5d001b"
def polygonColor := cell! "a100001c4026143f1a60fb665f5d001c"
def polyline := cell! "a100001d4026143f1a60fb665f5d001d"
def polylinePoints := cell! "a100001e4026143f1a60fb665f5d001e"
def polylineThick := cell! "a100001f4026143f1a60fb665f5d001f"
def polylineColor := cell! "a10000204026143f1a60fb665f5d0020"
def label := cell! "a10000214026143f1a60fb665f5d0021"
def labelX := cell! "a10000224026143f1a60fb665f5d0022"
def labelY := cell! "a10000234026143f1a60fb665f5d0023"
def labelText := cell! "a10000244026143f1a60fb665f5d0024"
def labelSize := cell! "a10000254026143f1a60fb665f5d0025"
def labelColor := cell! "a10000264026143f1a60fb665f5d0026"
def linked := cell! "a10000274026143f1a60fb665f5d0027"
def linkedTarget := cell! "a10000284026143f1a60fb665f5d0028"
def linkedShape := cell! "a10000294026143f1a60fb665f5d0029"
def raster := cell! "a239f41f1b7a18abd8ed4d9f11936895"
def rasterX := cell! "ebd2f7b1a9e51702285899299eacaea7"
def rasterY := cell! "4c87feb42bb83b0ac6cbef46c972274d"
def rasterW := cell! "0134dee116b296e01ccd59fe97857882"
def rasterH := cell! "d64300e3ef357cf2e8bdb2d348d1da68"
def rasterColumns := cell! "19723e155d713ac3b67b87036eeb41bc"
def rasterRows := cell! "0c3bdf006606fbe528202de602978b48"
def rasterBytes := cell! "d5f0abd86ebaf068862e9547c77950cf"
def mono := cell! "ee9d3cfafd7fe551a4631094ce769498"
def monoContent := cell! "75e35965e86a776cc4576d4382e95d8c"
def monoTone := cell! "8fc12273c61b346401a7552cdd66be7c"
def linkedMono := cell! "c1d68bf244c3bf12d0c265a6441fb901"
def monoAddress := cell! "c1d68bf244c3bf12d0c265a6441fb902"
def disclose := cell! "0b94891d561f9c6aa2ae7770e63f542a"
def discloseTitle := cell! "01ca9082c44877a660f253709bbc31f3"
def discloseBody := cell! "0f14a0db9d95e366702acfe88406e35b"
def choice := cell! "df1b4200fab723eabbb0c63b43923b09"
def choiceFields := cell! "d4be516d222b8a7375465f3a93789959"
def appendItem := cell! "00b19adeb26c314690b997c2f2706147"
def appendItemFields := cell! "00b19adeb26c314690b997c2f2706148"
def appendItemValue := cell! "00b19adeb26c314690b997c2f2706149"
def appendItemShape := cell! "00b19adeb26c314690b997c2f2706150"
def choiceValues := cell! "904629ab13b481c9605add140360d0c9"
def choiceShape := cell! "972c0460f50eb56a26aeaf8edf24a16e"
def fieldKey := cell! "babd6834c1beb60ccb3fb042f5a5fc5a"
def fieldKeyLabel := cell! "9d27a2560fae204d32e0d7746070bf89"
end Layout

/-- The parameters that take a field's label or kind cell itself, and not a
value. -/
def labelParams : List CellId :=
  [Layout.partField, Layout.fieldLabel, Layout.linkedTarget, Layout.fieldKeyLabel,
   cell! "0b0fadb7ef95c569509144dd2acae98f",
   cell! "23bf0deb0855f2f91d00d5d8968f3220"]

def functions : List Function := [
  ⟨cell! "6f49af7620696d771b7a9d00550795aa", "add",
    [(cell! "558b23a7bb86b251e9510f6da7aab770", "a"), (cell! "42cec7db784ab28ee617b5479bc46b7f", "b")], some "+"⟩,
  ⟨cell! "5c243e29c0dc824d2a78d8b46e5a42af", "subtract",
    [(cell! "f872895549eae8966eac4e46304b15dd", "a"), (cell! "292c41a1c52e76eb5f04464b19b20dac", "b")], some "-"⟩,
  ⟨cell! "a5e0524516e0966327d76d7dfee47ee3", "multiply",
    [(cell! "64965964de931ab59e57d658d7cbb1d2", "a"), (cell! "8c3a3aa08880dc6fa7e111a73a8af08f", "b")], some "×"⟩,
  ⟨cell! "d4b512c569b9a748aa2abf6c598fe557", "divide",
    [(cell! "b0acc6bc69597e0aabffce6d15e72eb0", "a"), (cell! "a9f66532b69243e9fd5c9ac80dbac051", "b")], some "/"⟩,
  ⟨cell! "cddd1a74c114f674ec71b2d166982832", "remainder",
    [(cell! "0ad69228f7509b12b3e1cd66e3056f92", "a"), (cell! "66f4f001840177dbe7028e46ea0f2a32", "b")], some "%"⟩,
  ⟨cell! "5a3d7f2620768e2f4091ea5a3c5945b9", "equals",
    [(cell! "3efad80789625401ff13e7ebb4073278", "a"), (cell! "e31588c22413a8762b8ca8447ee8a52a", "b")], some "="⟩,
  ⟨cell! "52f0e07d1cfc16566cca1312eea62a61", "less",
    [(cell! "c24095f003029f925b615adc8f66e6b4", "a"), (cell! "314686a255eec23af4a3c8b912e7b9f4", "b")], some "<"⟩,
  ⟨cell! "c9bcba42f991272425a1f4cf1788e989", "and",
    [(cell! "e5035be822167e31cee1b026a2dd605b", "a"), (cell! "c0f47ec864102b44ba9fe384612fcbab", "b")], some "and"⟩,
  ⟨cell! "859d55aa612c190a1d8726857ea8086d", "or",
    [(cell! "af74d4d3a05e494eac2603f649e9b19a", "a"), (cell! "f8b892d5a002345e9fc81b29163b9ed4", "b")], some "or"⟩,
  ⟨cell! "7cdb7721dd7cdab5a936c6c7f3f48f3e", "not",
    [(cell! "9a3431318c7d41497b3fb7d8374d9c2a", "a")], none⟩,
  ⟨cell! "640c5b08f987c238366e77fee5743ebb", "if",
    [(cell! "05c1e64859ace06f98dbd9c21ebc18a6", "condition"), (cell! "1bbb65fdb0cd0cf0ca52394fb183c326", "then"),
     (cell! "dd4b95c3fd1396cd3eca153d02c91008", "else")], none⟩,
  ⟨cell! "ecfc5e40505d0629ac72576b5f381a0c", "append",
    [(cell! "a7fa3cd2d952b21bd9100f99c1d9e35b", "a"), (cell! "13caac88fb91f667f28bfaf5676e8912", "b")], some "++"⟩,
  ⟨cell! "9ce08ff224e0b963a8b060cd1258c5d5", "length",
    [(cell! "7615d405f260010be701d4a33773f22e", "list")], none⟩,
  ⟨cell! "141f511e9c2c741398dd28668cd91715", "map",
    [(cell! "da3c469b81babc2555d0c2aaf69ec39e", "function"), (cell! "a8a1c1760627334080e14cd7dce042f8", "list")], none⟩,
  ⟨cell! "bec32089f717db8d14931ec15fa582be", "filter",
    [(cell! "e42324c9d9af0a20dc4642b0a9e0cd94", "function"), (cell! "71a7837f86039fd6930f9be5e3df2e25", "list")], none⟩,
  ⟨cell! "e9c4b25db76c04691a03a96d1abb953e", "fold",
    [(cell! "0d78bdc8be6d0ec4b92039afe99b249a", "function"), (cell! "cf06b748880156e3700e11f5afccf072", "start"),
     (cell! "a01cd4f036ff25feee0e4a253220a697", "list")], none⟩,
  ⟨cell! "9111cd7fd2e79bff65af8a17bd502b43", "range",
    [(cell! "bebdfe51128bddbdbb8fd42be24f28d8", "count")], none⟩,
  ⟨cell! "c8347cfca879562783d426f91328b1b8", "show",
    [(cell! "1b0a5cf30adcf0547bf4c6f7efffeec8", "value")], none⟩,
  ⟨cell! "8be94c0287981cd16f6d25f77b85e93c", "Nat", [], none⟩,
  ⟨cell! "0d405b903c2338e928fff8e976d74621", "Int", [], none⟩,
  ⟨cell! "4cfc5800e5940f5dea841a236f283576", "Float", [], none⟩,
  ⟨cell! "7ffde24f720d5a5a8d2dfc2fe41fccfc", "ScalarExpr", [], none⟩,
  ⟨cell! "11eb0da1d1bc549d8a9503eea5df9461", "FieldExpr", [], none⟩,
  ⟨cell! "a6b5ba76138c5676862a527f943a971e", "field expression", [(cell! "bf7ecd952bbc57c6973debc85d159e50", "function")], none⟩,
  ⟨cell! "abcbf9dc77d75899a8062fae3a03ee48", "analytic field preview", [(cell! "a224dfb6c58952cf8225d5bf7767af94", "field"), (cell! "effdbf7e16f8506cb6224ea84d70159a", "size"), (cell! "b8225656a1d550cd985b46bb70fc06a8", "material"), (cell! "8ffd53075162568ab3f5e1ef7c3dd667", "resolution")], none⟩,
  ⟨cell! "f953a0df54162c0d6fdb690320968553", "Text", [], none⟩,
  ⟨cell! "7ee4139cae4cf234fba954832c22a407", "Bool", [], none⟩,
  ⟨cell! "c49f205d823111a4b541e0f0063b64d6", "List", [(cell! "59295ade0021750cc016eadbaec6ea5b", "of")], none⟩,
  ⟨cell! "81b580321520669dd1221762362c250e", "Function",
    [(cell! "1d7791fc69fd20edc9d50a4e4b447125", "from"), (cell! "50d7adfc82af458f8422c320398b9781", "to")], some "→"⟩,
  ⟨Layout.row, "row", [(Layout.rowChildren, "children")], none⟩,
  ⟨Layout.column, "column", [(Layout.columnChildren, "children")], none⟩,
  ⟨Layout.indent, "indent", [(Layout.indentChild, "child")], none⟩,
  ⟨Layout.either, "either", [(Layout.eitherChildren, "children")], none⟩,
  ⟨Layout.words, "words", [(Layout.wordsContent, "content")], none⟩,
  ⟨Layout.heading, "heading", [(Layout.headingLevel, "level"), (Layout.headingContent, "content")], none⟩,
  ⟨Layout.faint, "faint", [(Layout.faintContent, "content")], none⟩,
  ⟨Layout.center, "center", [(Layout.centerChild, "child")], none⟩,
  ⟨Layout.rule, "rule", [], none⟩,
  ⟨Layout.pad, "pad", [(Layout.padAmount, "amount"), (Layout.padChild, "child")], none⟩,
  ⟨Layout.border, "border", [(Layout.borderChild, "child")], none⟩,
  ⟨Layout.panes, "panes", [(Layout.panesLeft, "left"), (Layout.panesRight, "right")], none⟩,
  ⟨Layout.part, "part", [(Layout.partField, "field")], none⟩,
  ⟨Layout.field, "field", [(Layout.fieldOf, "of"), (Layout.fieldLabel, "field")], none⟩,
  ⟨cell! "317149e7a11a128fcf663593380515ed", "number", [(cell! "c356e0d7e31a4859fa5b10c9b2cc2675", "of")], none⟩,
  ⟨cell! "a8e0ae90f569e8485cf51e759233a475", "count", [(cell! "51c60f7e8df75bfb1cd1b7c8a8011323", "of")], none⟩,
  ⟨cell! "1f69ef36f064749137baf0e16c170696", "content", [(cell! "afc20324d18afae369e9409eba08b433", "of")], none⟩,
  ⟨cell! "162cdf43aabfe4ec36ec8925f59067a2", "repeat",
    [(cell! "44e5289c4c5811d5642389a427b22afe", "text"), (cell! "c126ee6e7b3a61db2f83596c8cf17ecc", "count")], none⟩,
  ⟨cell! "924634389f1d340bd74978caba8585e2", "hasField",
    [(cell! "9ea98b7e6164d438d11b4916d4fe9e31", "of"), (cell! "0b0fadb7ef95c569509144dd2acae98f", "field")], none⟩,
  ⟨cell! "ee5de6892a2ffe88d54c23ac48e16337", "isKind",
    [(cell! "2c4fc598231c082183a746ffb2f8888b", "of"), (cell! "23bf0deb0855f2f91d00d5d8968f3220", "kind")], none⟩,
  ⟨cell! "c61b2a9658bc2efe71baaf6fa617adec", "elements",
    [(cell! "c1b15a8f3150beaad673e0df3ea74f06", "of")], none⟩,
  ⟨cell! "776b70fdb9e865facfba2df47e3de392", "head",
    [(cell! "4c29563a2fb2a56cedc1c26bb590a803", "list"), (cell! "7af78f07d8c88def525cf489890c10f4", "default")], none⟩,
  ⟨cell! "4f55186db6fdb8ed9bf73b7316394be3", "tail",
    [(cell! "53151143ee65af08bf81f7f7b8c6fe3b", "list")], none⟩,
  ⟨cell! "b4d9c0534d70c73217a083193c1ebe75", "isEmpty",
    [(cell! "178d6a91bebb26cfe6c16eb1d1ef5e82", "list")], none⟩,
  ⟨cell! "3c278d45fd0d9501a1c615513bf294e8", "nth",
    [(cell! "bbee302169b7abd3acf19b24c1d8fec7", "list"), (cell! "8961585b127d5db1c79d9ff3897ad525", "index"),
     (cell! "671e315261be595b6a6c057eb0135430", "default")], none⟩,
  ⟨cell! "5e93877427c68d2fd45ce9c97a8c7b28", "greater",
    [(cell! "9d43e5d4de4952975ed289c64a89db51", "a"), (cell! "1d97a9a6bb6299cab8367c437c98f77c", "b")], some ">"⟩,
  ⟨cell! "1a4aca54d076842a85cd11fc91315936", "lessOrEqual",
    [(cell! "5ae73ba3a8dfd825a9a925f6848cff85", "a"), (cell! "e0cdb1ed0961be50cb86d7515d4635f9", "b")], some "≤"⟩,
  -- 2D drawing layout constructors
  ⟨Layout.drawing, "drawing",
    [(Layout.drawingWidth, "width"), (Layout.drawingHeight, "height"), (Layout.drawingShapes, "shapes")], none⟩,
  ⟨Layout.line, "line",
    [(Layout.lineX1, "x1"), (Layout.lineY1, "y1"), (Layout.lineX2, "x2"), (Layout.lineY2, "y2"),
     (Layout.lineThick, "thick"), (Layout.lineColor, "color")], none⟩,
  ⟨Layout.circle, "circle",
    [(Layout.circleX, "x"), (Layout.circleY, "y"), (Layout.circleRadius, "r"), (Layout.circleColor, "color")], none⟩,
  ⟨Layout.rect, "rect",
    [(Layout.rectX, "x"), (Layout.rectY, "y"), (Layout.rectW, "width"), (Layout.rectH, "height"),
     (Layout.rectColor, "color")], none⟩,
  ⟨Layout.point, "point", [(Layout.pointX, "x"), (Layout.pointY, "y")], none⟩,
  ⟨Layout.polygon, "polygon", [(Layout.polygonPoints, "points"), (Layout.polygonColor, "color")], none⟩,
  ⟨Layout.polyline, "polyline",
    [(Layout.polylinePoints, "points"), (Layout.polylineThick, "thick"), (Layout.polylineColor, "color")], none⟩,
  ⟨Layout.label, "label",
    [(Layout.labelX, "x"), (Layout.labelY, "y"), (Layout.labelText, "text"),
     (Layout.labelSize, "size"), (Layout.labelColor, "color")], none⟩,
  ⟨Layout.raster, "raster",
    [(Layout.rasterX, "x"), (Layout.rasterY, "y"), (Layout.rasterW, "width"),
     (Layout.rasterH, "height"), (Layout.rasterColumns, "columns"), (Layout.rasterRows, "rows"),
     (Layout.rasterBytes, "rgba")], none⟩,
  ⟨Layout.linked, "linked", [(Layout.linkedTarget, "target"), (Layout.linkedShape, "shape")], none⟩,
  ⟨Layout.choice, "choice", [(Layout.choiceFields, "fields"), (Layout.choiceValues, "values"),
    (Layout.choiceShape, "shape")], none⟩,
  ⟨Layout.appendItem, "append item", [(Layout.appendItemFields, "fields"), (Layout.appendItemValue, "item"),
    (Layout.appendItemShape, "shape")], none⟩,
  ⟨Layout.fieldKey, "field key", [(Layout.fieldKeyLabel, "field")], none⟩,
  -- The random library's cells in progred/src/libraries/random.rs.
  ⟨cell! "f623f74deb375d0c1476ed4baed4bd3c", "random key",
    [(cell! "78727d568538f936fcb3e28c5961d0ca", "key"), (cell! "b71da70705ea6085786117b5c47525e7", "index")], none⟩,
  ⟨cell! "e8a99ada91800bca33709da0db80c29f", "random between",
    [(cell! "78727d568538f936fcb3e28c5961d0ca", "key"), (cell! "b71da70705ea6085786117b5c47525e7", "index"),
     (cell! "61213005b01abca2d4fb351cc4fe4d98", "minimum"), (cell! "4be40301b427aeed939ef079ab63cf92", "maximum")], none⟩,
  -- Math & color helpers for drawings
  ⟨cell! "3c78a32aa0d549e9e7043b82600438e3", "opacity",
    [(cell! "e8235c304e12ee6d79478a01975c4b0c", "color"), (cell! "9f58c2da73f1e0cf6fefde68a3f3166f", "alpha")], none⟩,
  ⟨cell! "b10000014026143f1a60fb665f5d0001", "rgb",
    [(cell! "b10000024026143f1a60fb665f5d0002", "r"),
     (cell! "b10000034026143f1a60fb665f5d0003", "g"),
     (cell! "b10000044026143f1a60fb665f5d0004", "b")], none⟩,
  ⟨cell! "b10000054026143f1a60fb665f5d0005", "sin", [(cell! "b10000064026143f1a60fb665f5d0006", "x")], none⟩,
  ⟨cell! "b10000074026143f1a60fb665f5d0007", "cos", [(cell! "b10000084026143f1a60fb665f5d0008", "x")], none⟩,
  ⟨cell! "b10000094026143f1a60fb665f5d0009", "sqrt", [(cell! "b100000a4026143f1a60fb665f5d000a", "x")], none⟩,
  ⟨cell! "b100000b4026143f1a60fb665f5d000b", "pi", [], none⟩,
  ⟨cell! "b100000c4026143f1a60fb665f5d000c", "neg", [(cell! "b100000d4026143f1a60fb665f5d000d", "x")], none⟩,
  ⟨cell! "b100000e4026143f1a60fb665f5d000e", "toFloat", [(cell! "b100000f4026143f1a60fb665f5d000f", "n")], none⟩,
  ⟨cell! "b10000104026143f1a60fb665f5d0010", "toNat", [(cell! "b10000114026143f1a60fb665f5d0011", "x")], none⟩,
  ⟨cell! "b10000124026143f1a60fb665f5d0012", "concat", [(cell! "b10000134026143f1a60fb665f5d0013", "lists")], none⟩,
  ⟨cell! "b10000144026143f1a60fb665f5d0014", "Value", [], none⟩,
  ⟨cell! "60c2947550c7bc6d4db0ad71bbe06951", "absolute", [(cell! "3a47b1bd8d028d173a89497d9c3a074d", "x")], none⟩,
  ⟨cell! "4d50c4f79e727832b184c2e204f9161b", "minimum", [(cell! "4ef69d18dd225f4708d1c9443ef23081", "a"), (cell! "2444cf6c3f175aefa9ab49e1db8d86df", "b")], none⟩,
  ⟨cell! "35738e7d32c2e4a5ae3eaf3ad265b820", "maximum", [(cell! "dc6bebbe832a0dd73db15a192cfba114", "a"), (cell! "c63e2cea0ebd21c449e4eed81859af9c", "b")], none⟩,
  ⟨cell! "a8b4aac0f33cb440e7fa017473be1438", "implicit sphere", [(cell! "6d7bd012abbcf9ac6d3a9f533f0821c9", "radius")], none⟩,
  ⟨cell! "942faa01eea105199b677edb4bdf5b2f", "implicit box", [(cell! "088c17282b92853eae13d8d26b1b7e14", "width"), (cell! "07837fe702277cb47fb75bb1ab6c8859", "height"), (cell! "c94aa90bd720168b254ef483fe03fb4b", "depth")], none⟩,
  ⟨cell! "8380263980a3024ef0a5c6fe2376ac45", "implicit union", [(cell! "34709b639927c25b34495ce0c95c7fa4", "a"), (cell! "bfe7280cac1e415b5d83330bb2302a34", "b")], none⟩,
  ⟨cell! "f51aa297e6b1ce780fd21bdce5b2a25b", "implicit intersection", [(cell! "ae712cfcf487a345ed20b7aa7146dcf5", "a"), (cell! "b8fab2cd268818c1e46413e3db1ca71a", "b")], none⟩,
  ⟨cell! "458020b76692e81b258f95d023632edf", "implicit difference", [(cell! "8c364cd16bae60a069f46e9c261bb0bc", "a"), (cell! "3d5ceafc5e7b4354c6e7597c62aa2451", "b")], none⟩,
  ⟨cell! "1a3638a2339e800c56dab91a70acef5a", "implicit translate", [(cell! "d9a60d83d76c84c9b869c89b07b9652c", "solid"), (cell! "4310369a60cb82091678f9cfa88b804a", "x"), (cell! "a225426a8f7c1acecaf0c7cf6fb1dd87", "y"), (cell! "7a11fac9931b4119a79660258eefe079", "z")], none⟩,
  ⟨cell! "4582e9fac1e63d108552f602047e6e75", "implicit preview", [(cell! "20dd7ea1ef9e76c679e44552838a4c14", "solid"), (cell! "37fc02f1b057ea7a6d7712a79e742b17", "size"), (cell! "bf99aec93b5932333a3b4bf831673e65", "material"), (cell! "b107b29f6a20043cfbab348c8f1bd3c2", "resolution")], none⟩,
  ⟨cell! "797e5130b5d51782a474df27c8f2ff54", "machining preview", [(cell! "121e7cb7c242b6df44cb66e53e0e47c4", "solid"), (cell! "6e920afff2132489cc8766930916c9cd", "stock"), (cell! "06fcae9aa9e999f6f6b5e530c4950628", "radius"), (cell! "4264df85a06dba6feb71cc5a63fa1d65", "stepover"), (cell! "9184d8c6e8e1930713af50de9462e89f", "stepdown"), (cell! "8856d3a4dc8b76e1358a8e0e661e3d5f", "floor"), (cell! "aa48a83ad3cf99419c3ba6b420c0366b", "allowance"), (cell! "4b74d8569a3a553cf2b4fd5bb3049c5f", "clearance"), (cell! "f1b1084fc9100ed2900815ab96680487", "face")], none⟩,
  ⟨cell! "a40001014026143f1a60fb665f5d0101", "machining preview request", [(cell! "a40001024026143f1a60fb665f5d0102", "solid"), (cell! "a40001034026143f1a60fb665f5d0103", "stock"), (cell! "a40001044026143f1a60fb665f5d0104", "radius"), (cell! "a40001054026143f1a60fb665f5d0105", "stepover"), (cell! "a40001064026143f1a60fb665f5d0106", "stepdown"), (cell! "a40001074026143f1a60fb665f5d0107", "floor"), (cell! "a40001084026143f1a60fb665f5d0108", "allowance"), (cell! "a40001094026143f1a60fb665f5d0109", "clearance"), (cell! "a400010a4026143f1a60fb665f5d010a", "face")], none⟩,
  ⟨cell! "a400010b4026143f1a60fb665f5d010b", "drawing layer", [(cell! "a400010c4026143f1a60fb665f5d010c", "values")], none⟩,
  ⟨cell! "e7dd77c42582099a3608d1ca087c7363", "machining code", [(cell! "73571cc52b7ce5642bdb718b00362f6a", "solid"), (cell! "3c0e6f43ef7905a59d6e4d295ae9dfa5", "stock"), (cell! "57fbc515d1dadafa08cc346f190fd679", "radius"), (cell! "a958f085bb6019c88e58f3cd5ea45580", "stepover"), (cell! "1a97e00a5e94264f278c3639d8339002", "stepdown"), (cell! "c09a39ff5d82eeb8bbb5fbc4b2dd984d", "floor"), (cell! "84f159a584c5d08623fc865440e7e813", "allowance"), (cell! "8e750c6461f1fdaab7da5a59e5cb5769", "clearance"), (cell! "31f4469307b03f6cee2b89df95d4af30", "face"), (cell! "5190031043ca1fc3207fdc38ae464987", "feed"), (cell! "51838cf931040e32d8d653c88015e297", "plunge"), (cell! "30094e3c9305383a18fbf94d2a6d432b", "rpm")], none⟩,
  ⟨cell! "74e347b8834595fdc1251e8371db4a1a", "maximum of", [(cell! "37285e41ac80732b3e7fd23fd3ba6f5f", "values")], none⟩,
  ⟨cell! "da67a10109018d6b5fba8f8b26a96ba5", "point 3d", [(cell! "d7554d04a050e694d10e305513f91034", "x"), (cell! "59fe8b4ed16ce1d64a71b42aba214e67", "y"), (cell! "6ecb8c91e1ccb850b20a08a518c143d5", "z")], none⟩,
  ⟨cell! "4c995e5aff02e342b1bee6b4822556d0", "unit vector", [(cell! "4464ba5d4067961ea308c26ec63c7d0a", "point")], none⟩,
  ⟨cell! "95ad0b6ea7fd23716e7e90c27a315c21", "diagonal paths", [(cell! "8aef0164573336d2d2b73edc2b823f1e", "surface"), (cell! "bc481fe315128550959d11fc03add87a", "normal"), (cell! "f94521fca983c319f96bbc5fa7ef4f59", "density"), (cell! "c3662bc06527080dbbc934a8c4a634c7", "samples"), (cell! "39b382c1230af1856c117de28713abc0", "radius"), (cell! "b86c1e624ee1b89d4e904a32d0bf5c3f", "engagement")], none⟩,
  ⟨cell! "3e21729081444bb83d37a353c98fc9c9", "knurl preview", [(cell! "a444aade1c51eea8460c0cd2970f1a47", "solid"), (cell! "f2b0bf90056eabe47b6f862b9d239577", "size"), (cell! "dad715a351f5bf4573c9cb35158bd070", "radius"), (cell! "0743437b906a4d76148c98d8fbededa9", "material"), (cell! "63ef5f5d7df230e36dc178e06b478ba1", "paths")], none⟩,
  ⟨cell! "8f5a7c91d8d54b9ea11c570c00000001", "knurl preview request", [(cell! "8f5a7c91d8d54b9ea11c570c00000002", "solid"), (cell! "8f5a7c91d8d54b9ea11c570c00000003", "size"), (cell! "8f5a7c91d8d54b9ea11c570c00000004", "radius"), (cell! "8f5a7c91d8d54b9ea11c570c00000005", "material"), (cell! "8f5a7c91d8d54b9ea11c570c00000006", "paths")], none⟩,
  ⟨cell! "c9e218f28be35e2577d0e4c700df4549", "machining code with knurl", [(cell! "28438603cfb2c3b42fafc18f2e6aca11", "solid"), (cell! "638dfd980873a44fbeedf82c8901ed15", "stock"), (cell! "ab23043b2cd48ee1746d3e08d7cae3da", "radius"), (cell! "858701d22b2cedea03cedfb805bc2909", "stepover"), (cell! "8bd7110227b82f3f98cf6cbf28180031", "stepdown"), (cell! "c25efc280a7a255fd5cb4ca0e21caaa9", "floor"), (cell! "2c14a5ebf1d9e003721b2a5c5c3311a7", "allowance"), (cell! "6f23d9289d81f09fbdd88ae76939b797", "clearance"), (cell! "0fe3d69da759d99ab95add83c48df075", "face"), (cell! "a508b7f24e00ac2e31014365cbdceab3", "feed"), (cell! "224a066a3c5c98e68b8b2a400a6e717d", "plunge"), (cell! "f9d02d8e34203c72df6e0901ba694b2c", "rpm"), (cell! "70b9750e60c63e4c3eb8ee6f4e318b29", "paths")], none⟩,
  ⟨cell! "7d8274213c7c55eee291f2a5cade273f", "knurled stock preview", [(cell! "fe3aa45d414eb86ea892c8a839ea58eb", "solid"), (cell! "7105873fd9c3545faafae6754d12431d", "size"), (cell! "874f45e1ac7672ee9068189964139888", "radius"), (cell! "41ec567ae98e9276a0c10e52b868bc5b", "material"), (cell! "07483bcfb6d7f36306e74c1fd8af772c", "paths"), (cell! "33b515b67dbb1c790b240eba359ce306", "resolution")], none⟩,
  ⟨cell! "34a78eeb7554f247728951987f869fa3", "stock timeline request", [(cell! "e3d9524bb1c328efbe79ac9e3c5dda38", "solid"), (cell! "6bfdbb1793388e921531bc1b3ebe92a6", "size"), (cell! "ce39afef5ef3c5a467fe22ea30fc07b1", "radius"), (cell! "eaa24772342f6134085fd90b71079874", "material"), (cell! "871d89949a542262cb76f241802d1806", "paths"), (cell! "74dd8bf7787716be8ca350bf59bec956", "resolution")], none⟩,
  ⟨cell! "8f5a7c91d8d54b9ea11c570c00000007", "knurled stock preview request", [(cell! "8f5a7c91d8d54b9ea11c570c00000008", "solid"), (cell! "8f5a7c91d8d54b9ea11c570c00000009", "size"), (cell! "8f5a7c91d8d54b9ea11c570c0000000a", "radius"), (cell! "8f5a7c91d8d54b9ea11c570c0000000b", "material"), (cell! "8f5a7c91d8d54b9ea11c570c0000000c", "paths"), (cell! "8f5a7c91d8d54b9ea11c570c0000000d", "resolution")], none⟩,
  ⟨cell! "621ab5a842c84b3b9e1c525aab95199d", "world sweep group", [(cell! "63b4c434dcaa490eb108e108d2ea0d4e", "direction"), (cell! "7c403a58304f4debbe4e6748004f323e", "paths"), (cell! "eb8735017591425d9ee8a2abfc955ca1", "radius")], none⟩,
  ⟨cell! "8da5e2522a4c4c3f945186105a554fb4", "indexed sweep group", [(cell! "6b88c555c3884ff3b48d1a93a46e4f09", "face"), (cell! "8aa14b52a4ee493daedac798217dbfb8", "paths"), (cell! "9aeee52f23784aaabf6a0205429ae76f", "radius")], none⟩,
  ⟨cell! "c48696d825824c9d9cf765f47818247d", "Sweep Group", [], none⟩,
  ⟨cell! "d770530b658843f487f39d662deedd0f", "observe producer", [(cell! "54c7e1209f33493c8cfadb8e283454ec", "value")], none⟩,
  ⟨cell! "7aad240a9f4f4474a88874753f14ffee", "observed sweep review leaf", [(cell! "dd6efced154d41d6b1ab27453d41c5d1", "label"), (cell! "0f5bd34699d549de8eae15a55b03167f", "paths")], none⟩,
  ⟨cell! "49d6f348f0f49a96930e692031c4160e", "sweep review leaf", [(cell! "f96254cf281b3af0d306c7cfa9a7c769", "label"), (cell! "8eb1ac2f1768e7596628b491d7350216", "paths")], none⟩,
  ⟨cell! "19ffc7f88eed622538834ce1203512c1", "sweep review group", [(cell! "0ce519902c4aafb094cc509b446fa498", "label"), (cell! "d0be5177f821ed4ef57f36250a4867e2", "children")], none⟩,
  ⟨cell! "02e8d93486ab7f1d0bad8e46f52b895f", "Sweep Review Tree", [], none⟩,
  ⟨cell! "7594726b7653334be56d930248bc5140", "grouped ideal timeline request", [(cell! "359d0e6c9456826d8e4b2c1a072837b2", "initial stock"), (cell! "700785618c3753ecc3dafc4aa5a3b596", "size"), (cell! "580fcdc9ede05c9f51695783d5a7f041", "material"), (cell! "564d5fa3a6d987d7158959ef889d9732", "tree"), (cell! "f7d89441dc037002868d01599f565e35", "resolution")], none⟩,
  ⟨cell! "82df2009250536ee677a18cda9dc49f4", "Sampled Raster Plan", [], none⟩,
  ⟨cell! "e37794b0d4c9bbfd13a13b9e38530a94", "sampled raster plan", [(cell! "d4b2fe49b10c1dd9ed979a9b9c84c954", "field"), (cell! "8875dee2c06f6e9e238f3db6edc3cc4b", "stock"), (cell! "7c7b886f0997e94e38a2b8c398c58253", "radius"), (cell! "8634ffa1e691cf84fcc79b039dcdafb0", "stepover"), (cell! "993e52b98788f9fa2675cdc040dbff3e", "stepdown"), (cell! "50fc3865fbc49f4b7f91de7354ca8709", "floor"), (cell! "75c3468140a742c0a4fa54a5ce88868f", "allowance"), (cell! "cfd946ef571a250819af8b96f3840b98", "clearance"), (cell! "8c691ff06b58249f304717e7af620cb6", "face")], none⟩,
  ⟨cell! "f4ff2291f913a4c203b1f90ea7313677", "checked raster levels", [(cell! "532b2ee98c6771f64eed0489bfc9ac7c", "plan"), (cell! "95580c26812bdac66a340e667c158eb6", "indices")], none⟩,
  ⟨cell! "e3e7cd7b3acb4a2acbc9548e11fe848e", "raster level paths", [(cell! "751a837e72f5affd65222398d61ded49", "plan"), (cell! "9803e41bca6076c725db4f3dad0e8e37", "index")], none⟩,
  ⟨cell! "36313fc062a1df3a677232a7fb1f3bf6", "raster plan summary", [(cell! "18e07c629d27864dd0246948c122f079", "plan")], none⟩,
  ⟨cell! "66a13b2fe4c35444331e16c7a4326748", "Material Snapshot", [], none⟩,
  ⟨cell! "551783d06987445fc067a91a6072ea7d", "Material Candidate", [], none⟩,
  ⟨cell! "0f94e9394d2980d31d00601bf079fad6", "Material Probe Policy", [], none⟩,
  ⟨cell! "7e38346cdb957971ed17ec068c5e0dba", "Material Observation", [], none⟩,
  ⟨cell! "c1a7ad05304f57980ee58440a7fa61c0", "Material Selection", [], none⟩,
  ⟨cell! "c78002c7bfd077a7ae4db273b56fa747", "Material Stage", [], none⟩,
  ⟨cell! "4e8153d1aa82a1d78bf249b70b1eba7b", "Material Plan", [], none⟩,
  ⟨cell! "bbe744b7849407258037b0faf26ff8a6", "material candidate", [(cell! "daa9474acf5f5135629a7aac5b944521", "label"), (cell! "4b9c456f763ae41555a2827b8cf549a8", "paths")], none⟩,
  ⟨cell! "44a8e01f7236dafe16eb4a5c79433d97", "observed material candidate", [(cell! "70e7396972dfe26e87bfccda65ad6fdd", "label"), (cell! "5acaf2f54cf59e0434b65603fadae930", "paths")], none⟩,
  ⟨cell! "228fa5196f3e3504f593d794e9254c0e", "material probe policy", [(cell! "3f72d57f6b1ce98f74255f7ee4d09398", "times"), (cell! "3d030df50746fd288c02b16d47f42437", "offsets")], none⟩,
  ⟨cell! "729e2c24eca574a7328368f408248508", "standard material probes", [], none⟩,
  ⟨cell! "a500dc2bb187b40fc2cb5b472055b1f3", "observe preceding material", [(cell! "c7abd41d36b05633dac0c80e5f60102c", "preceding stock"), (cell! "25fd4980a8976a87f670be58c0b2ae12", "candidates"), (cell! "2fbc8d694e52a3948307facde3bf4296", "samples")], none⟩,
  ⟨cell! "6f891b2e9401916c91ec49e4143e765d", "keep all candidate rows", [], none⟩,
  ⟨cell! "53d801b93e81711bf0b1780c9e299139", "sample-witness-selected rows", [], none⟩,
  ⟨cell! "db9a3f45656874fc71fe667c6556dc17", "plain material stage", [(cell! "1ffb85f962512184fb56e25029909d63", "tree")], none⟩,
  ⟨cell! "8d11665142745e88b3003b057b20d1af", "witness material stage", [(cell! "cb2e356bbe6a626bdc6ec9d07ab2c6d3", "label"), (cell! "f57721a3bd5f7356ccaaed3fe93766b0", "observed batch"), (cell! "74e94e4af0ca875e27d077b82ce9689c", "selection")], none⟩,
  ⟨cell! "45f95226b773e9fbe5f782cd7fa10999", "compose material review", [(cell! "33417100f2964a662510adaaeaf7b8af", "initial stock"), (cell! "efa2bdd39727a73a7d3d04a6790b82e4", "label"), (cell! "b6ff3ea8eccd15ca617125785da467ab", "stages")], none⟩,
  ⟨cell! "72605dab9d44c8cdbd892e387888e97d", "material review preview", [(cell! "f63619c1fe0230953ec8bf65db9a4471", "plan"), (cell! "083223086c2aa204ae39c393c9082821", "size"), (cell! "98b927f20ff8df2d8c065be775294940", "material"), (cell! "88da08bc8780afe1ae8601f9aca56328", "resolution")], none⟩,
  ⟨cell! "3a3bb53c9d3c49ad09a02b1c63d8bbdf", "material review report", [(cell! "e89d36d58ba1f40d749f27eb0dd7f560", "plan")], none⟩,
  ⟨cell! "bd4c4f1ec2f88d9a024399705b66ef63", "material row evidence", [(cell! "9fcc2d852808559d343765664866f9cc", "plan"), (cell! "6cae01532cb9822cd283aeb9011112d8", "stage"), (cell! "34172305127eec2bf1b309eb1c13f58d", "group"), (cell! "df1b77ed338022a45df6649e67e8bcef", "row")], none⟩,
  ⟨cell! "f1a06bbe69b549c58bfd602ca537d36c", "ideal timeline request", [(cell! "0ea4e2239e1944dfb6b96888a5f98ae3", "solid"), (cell! "4ca42d6a295a47f682ed0d14c1cbff48", "size"), (cell! "dcf5c18347a44f7fbd0757399097d20a", "material"), (cell! "90a723af8adb400ca48ddfb57bd83823", "groups"), (cell! "cdca6cf220194bda8cbbd228fcf1abda", "resolution")], none⟩,
  ⟨cell! "8f5a7c91d8d54b9ea11c570c0000000e", "ideal swept surface preview", [(cell! "8f5a7c91d8d54b9ea11c570c0000000f", "solid"), (cell! "8f5a7c91d8d54b9ea11c570c00000010", "size"), (cell! "8f5a7c91d8d54b9ea11c570c00000011", "radius"), (cell! "8f5a7c91d8d54b9ea11c570c00000012", "material"), (cell! "8f5a7c91d8d54b9ea11c570c00000013", "paths"), (cell! "8f5a7c91d8d54b9ea11c570c00000014", "resolution")], none⟩,
  ⟨cell! "5b8403dfab399eb2db98996755b78291", "indexed machining program", [(cell! "d3109eebaf529c45778ec551d90d4ab3", "solid"), (cell! "69766625242abf2a08b739ada1d728b2", "stock"), (cell! "fdc4901b026b527ac9929d7af32bb0b4", "radius"), (cell! "92d8f1b90f12cc66b075b67aae8d97b6", "stepover"), (cell! "9f3b585672772392288f053a4bc9606b", "stepdown"), (cell! "9ada9084074c09ea8d81e3274d7e3ec0", "floor"), (cell! "496a5562734e8baec4b35f806c103ef6", "allowance"), (cell! "e5b2f68849e3b8af4c19b3d20d64359a", "clearance"), (cell! "892c74e3a8c623105fa9c2cadf346564", "face"), (cell! "956ec5ccd2116ab9dd94220e1066022c", "feed"), (cell! "54642c4e4e546cceab4da52495674d8d", "plunge"), (cell! "24ac0ed4c74e37882b51e37c49aaf31d", "rpm"), (cell! "31bea19332233d3d5a9e320b1073ddc6", "paths")], none⟩,
  ⟨cell! "b9707f9ffcc8012c77c18b51c5b5dd78", "invalid machining program", [(cell! "64729a816f75de80bc73a5af2fc0693a", "message")], none⟩,
  ⟨cell! "2711ed5fe919c40ab07e3ec7eca597ce", "Machining Program", [], none⟩,
  ⟨cell! "0a9476d5a650dcefa2fff41d0cd05fa6", "apply", [(cell! "c5c4eb64fd5125f064294cf8d9af203b", "function"), (cell! "95d6c553f42e5c8b8584d2f2c19c6af0", "argument")], none⟩,
  ⟨cell! "c75b08b7711bbdcc4cb2401746902a64", "apply two", [(cell! "67a13214fc51374098af87e9e5429644", "function"), (cell! "d973f4499694b47b92eeb8be5e1ec91a", "first"), (cell! "a7cc208a132b94c01f44923773762d4e", "second")], none⟩,
  ⟨cell! "db0d67d7b8de0cfbdc1adf8b945f9ce9", "ball tip", [(cell! "b36456579c249897d1a06a5727976693", "contact"), (cell! "4f82f7184ecec5722cad23357a92c637", "normal"), (cell! "646b2230b00250e00d74040d911102fa", "radius"), (cell! "b8993f6a600cb85aee8bd934c820486e", "engagement")], none⟩,
  ⟨cell! "553e53a1c2521629efab18c928d3b78a", "checked toolpaths", [(cell! "605af501fe8aecb841eefa501be198a0", "rows")], none⟩,
  ⟨cell! "e47c03d31079870bf5c5a8e8c0e3abe1", "invalid toolpaths", [(cell! "0d71ad20a3924e5c7e336dca8df96057", "message")], none⟩,
  ⟨cell! "f8e3796a32a4c1ddcdaa8626462f44a1", "Point 3D", [], none⟩,
  ⟨cell! "fac3f051acf0a340e1ac826012bf2db0", "Toolpaths", [], none⟩,
  ⟨cell! "1942dd6e686771fd147178898de43230", "sample plane", [(cell! "ce04d9dfb63f3b326afd7d3c750deaa5", "field"), (cell! "b11968df29ff958669038e73fdb1a4ef", "extent"), (cell! "2947a6194313d061265975d27ec6489a", "z"), (cell! "3962b05db8902a1480420bd9b126ed2e", "intervals")], none⟩,
  ⟨cell! "55d0d1aed0241b57aad820edcec835ea", "sample plane with policy", [(cell! "5c9987885ea8176a5bbea851b9122c1b", "field"), (cell! "0cadb726c9c01260497c7b8a56dc7356", "extent"), (cell! "cc35ffd7876962474486b23cba1b27f3", "z"), (cell! "23079054d71990515d3b417dc234f23f", "intervals"), (cell! "b2e5023273f0eaf7682a00e7e0c51111", "policy")], none⟩,
  ⟨cell! "4dfdad90cc42742d5e1c70c6e0cbb671", "review layer paths", [(cell! "ca793a245303e6cdc399f82a4394a1f5", "layer count"), (cell! "ad0b948c6af756ffaf917ff33f6eb6b4", "queue"), (cell! "cd425230718e6b9641a14a6848ac8fd0", "strategy")], none⟩,
  ⟨cell! "dfc5d6234af98fbc070cc8513bd5fa81", "layer queue preview", [(cell! "605310ef0933fcffbcd92394fa5d0ed6", "queue"), (cell! "3cfd332682a426eda8f47160bf54150e", "paths"), (cell! "665bb62552539b4f4effbc7062f22727", "extent"), (cell! "971208a9a173269d514c8d8e7350bb88", "radius"), (cell! "3c82fbd31f905e7d4d0c9c4bdfdb52ae", "resolution")], none⟩,
  ⟨cell! "e5d1110ba62e258351efcabb414e64b4", "boundary layer schedule", [(cell! "8f9b673ab8832a3a9f59afe30e11c146", "boundaries")], none⟩,
  ⟨cell! "c62b513165b7869de023d72bf35337a2", "schedule layer count", [(cell! "af86647f95dc8ada2f21570956b887a9", "schedule")], none⟩,
  ⟨cell! "d1cd17af069d9848ac174fe242ad6eca", "sample scheduled levels", [(cell! "c6bed5d38ba3f7fcb36bb09882c7aa25", "field"), (cell! "65f44419ae56f71b7efb8df1bb5b626f", "extent"), (cell! "f4fd8aa96fc36ea1439d9db357a49d93", "intervals"), (cell! "12157afd03c215bd1722a031a68014d5", "policy"), (cell! "adefd3be046ce47984d6eb33fbf7e585", "schedule"), (cell! "26048473dd733d072fe5bcc5f3225903", "index"), (cell! "1419d70481eb6bb9c1a8f26fa8b38d8d", "levels")], none⟩,
  ⟨cell! "3b3ab72b037d87095e8ec39c79b948ed", "sample plane levels", [(cell! "7767dcc284fbcf2ca5bc8c88daac3037", "field"), (cell! "b47db8d0e73d91aac72089c7c4a172ab", "extent"), (cell! "9ec88264301deb15ee637adeb621e183", "z"), (cell! "e1b85f848463a994561042d65725c9b8", "intervals"), (cell! "cda792411001fbc442b8f991dec3aca1", "policy"), (cell! "f08954d18e4fcb1944ae21a612dc2c9e", "levels")], none⟩,
  ⟨cell! "c074f280428b342e3b493f3e7113e944", "ordered level contours", [(cell! "bd61269dc90673ef81c98c5075feca1f", "levels")], none⟩,
  ⟨cell! "aecb640609e853e01c7af18150164998", "contour level at", [(cell! "a26bc51b86abb025dbc504dd543d869d", "levels"), (cell! "5837c3a4e37acb87990611e73ee2f727", "index")], none⟩,
  ⟨cell! "44c9ede56a04f9ed2c8792c37f715e3e", "level path preview", [(cell! "eef09a9f60e3718d25fe117c9033b6ab", "levels"), (cell! "cdb6b6579d6680b2ff947eacdec7e63d", "hatch index"), (cell! "385c2818ddfa5d8ea4b82cfd4ae0cc4a", "hatch")], none⟩,
  ⟨cell! "130facfe4f20a011e023a7c3670bb216", "invalid contour levels", [(cell! "21a878d1b271821c9e457f1a8bbfb619", "message")], none⟩,
  ⟨cell! "dca18b499e1410bfdb799863f174e894", "Layer Schedule", [], none⟩,
  ⟨cell! "45339fdcd72be6d8ead8b83d945eec12", "Contour Levels", [], none⟩,
  ⟨cell! "b9d2301d8415abcbd08dabed8da3bfca", "layer strategy", [(cell! "79b6b539b7b380b46f0f0bcbebdaf77d", "levels"), (cell! "05b96d698ce8a5c5a4f41bc027eba6ae", "hatch index"), (cell! "fc6a5ebd6130cfb7a49eacb4b82dec23", "spacing"), (cell! "65f4113902dd4ad0b5860d0fb41883d7", "angle"), (cell! "ca3bc944040401be5cda86a8a6ecf5d0", "phase"), (cell! "b53a7a64968fe674007b7c51e7d64fc0", "intervals"), (cell! "03ac8b25e1c602acf4d65cd25601c51c", "policy")], none⟩,
  ⟨cell! "29b52120c133cdd1c2a045847c86d99d", "observe scheduled layer", [(cell! "2351bab46d9346ead08f77a4dc57744e", "field"), (cell! "7f1d4dcafbbe2d1bf1202c93c8fcc7ed", "extent"), (cell! "4f154b0eaefc820d36b4d53c1b9f245f", "schedule"), (cell! "cfc42c127df7c684ada246bc9280caad", "index"), (cell! "d61868092208536faac36f9c87e6fdfa", "strategy")], none⟩,
  ⟨cell! "f68de4d3c15a516ee533053411c0696a", "scheduled sample height", [(cell! "bd5e2c3a798b1bbe53da7f9a498b556b", "schedule"), (cell! "e56db7a46a9be3ec43b51ffcb42ad48f", "index")], none⟩,
  ⟨cell! "092f1e1daab04aadf618150aaa181433", "band adjustment", [(cell! "a0100b67fa5643f9ba5d0e5b1e5eba55", "start"), (cell! "7f8e480f984e75c0ba0689b3be5ae5f6", "stop"), (cell! "e5148b9619fed6e1cdba853f34ee9604", "index"), (cell! "a4fca2a29b011d32d3e4948cb55db20e", "value")], none⟩,
  ⟨cell! "116fb316baadddd23392dac1082bb2c5", "circle paths", [(cell! "641491bcd35a1a4295bbe5d17119ff60", "radius"), (cell! "359d570b4b2549100266d5bf8841825f", "height"), (cell! "22ce41c66c8b633c1020c03e20ad6d93", "sides")], none⟩,
  ⟨cell! "8a0c83305de10eb589042e944654b054", "tangent circle paths", [(cell! "720500a3a6c3d84756ee3d2dd103f7fa", "minimum radius"), (cell! "0110936e9a68ba007471d1ad3f15c06c", "height"), (cell! "9e53d86d306f4fef7301d23b1ccd83fe", "sides")], none⟩,
  ⟨cell! "10006ec47a6f9decb2e3059b7ca147d6", "nested circular centrelines", [(cell! "5c4172a8c8fdd4980afd4d11c545159e", "inner minimum"), (cell! "0dd03c78496a7edb84d4f09ccb694cec", "outer vertex"), (cell! "73ff0551b64524a6b8a9dbb78367e0a2", "sides")], none⟩,
  ⟨cell! "67fa6302749982b0136e78e33883e92e", "circular clearance preview", [(cell! "d8486c752a732836aeb5cf99a7216bac", "nominal"), (cell! "c51dd5466377d6791edcb14ab2742fa8", "outer"), (cell! "4e6c40392f3c2d4e59103cb4f8ee5844", "inner"), (cell! "671364070aa2f0647668357221f037f8", "hatch"), (cell! "28e59870c3a7aff0235b9a5c718c823b", "protected radius"), (cell! "ab5ddf15fea26793d379eb8bdfe012a8", "extent"), (cell! "fa1044caf51d88f971ade995dcb9b54a", "envelope"), (cell! "38039817596e7a3526d341c0fd4e80d7", "resolution")], none⟩,
  ⟨cell! "94aa6c3f26d36c80da4636e31b7b0562", "observed contour paths", [(cell! "2435a182d105207debfa93cbe2a12b7c", "observation")], none⟩,
  ⟨cell! "9816a70850264ba4f3158b893b89bcc4", "observed hatch paths", [(cell! "9339a9ef1d4b74a6f871002e8f7d90b7", "observation")], none⟩,
  ⟨cell! "258d9a71be77c4c16333fdcc5231d9e0", "planar path groups preview", [(cell! "41c23e8cb038cd2f381d3339983372e7", "groups"), (cell! "4e12b15c62febcb55d09a8ca11e449e1", "names"), (cell! "d363b145a41369badf140e5193c3b6cc", "extent")], none⟩,
  ⟨cell! "c0b74670f48fcdbe8d2ab5f369f7deac", "observed layer paths", [(cell! "5873d5b22cc3c6f45e77aafcd848198f", "observation")], none⟩,
  ⟨cell! "8758a61785984c31373e1e4a79c01b1e", "observed layer preview", [(cell! "cd2550c1a3371c3f239796dd9c42faf0", "observation")], none⟩,
  ⟨cell! "fda04066d425f9538b578e4973c4dece", "invalid layer observation", [(cell! "214ee833df00b362ae81cde2c20c6609", "message")], none⟩,
  ⟨cell! "2364bd9e22a8fe6ba8ffcb92c5510f20", "Layer Strategy", [], none⟩,
  ⟨cell! "16eba6bd69ee815dfe34407cc917bac9", "Layer Observation", [], none⟩,
  ⟨cell! "3413dd7dfb442dfe57ecbbecb259dd03", "slice contours", [(cell! "4b7388b021d2a5aa2c8ef7459fa4dafa", "slice")], none⟩,
  ⟨cell! "f1e2b8fd0eb7433e6be822de21d1535a", "scanline hatch", [(cell! "43b40857c57f705acfc26c7f6ab3088b", "slice"), (cell! "c627c3ac704da493a89ffd0526555d8e", "spacing"), (cell! "7316c427377501e625c5dc1625f3f3b2", "angle"), (cell! "e5cd6bbfb65f83b3923ed6a1fe53340d", "phase")], none⟩,
  ⟨cell! "bf531aad29502145c623c21eab487cdf", "combine paths", [(cell! "85d51ba536cca9c44ab2b8c37daf8193", "first"), (cell! "8ebe68d4c2efcc4cf64525bff5bad49c", "second")], none⟩,
  ⟨cell! "9a72b9043024ab1dc27a2e19714ddfeb", "collect paths", [(cell! "661481f42d146e13a31ca3f4812c6224", "groups")], none⟩,
  ⟨cell! "3943a9119134ff6fc303b026b809ca80", "layer count", [(cell! "9859864c2ced7164e06b60a6fbf55149", "bottom"), (cell! "adcd8ac2286f40ca9c23e0b47c608bf9", "top"), (cell! "9f586b595093c0137ad6adfda2d97197", "pitch")], none⟩,
  ⟨cell! "0a43106fdd82e4901e7d1a40fa7c20dd", "layer center", [(cell! "5f0a11cdd8e4421cbcd1ef469d79fa31", "bottom"), (cell! "809edd9dd79c1c834e3fc77d32c0f758", "top"), (cell! "aef405948cdf66b54958de22138f4920", "pitch"), (cell! "afe17243c7dd0645cd2e8a600bc6c5e1", "index")], none⟩,
  ⟨cell! "96ae0d7bea8810f442675f8ad1ac1873", "invalid slice", [(cell! "687e405055dfa7756bcb32d34bf3e124", "message")], none⟩,
  ⟨cell! "cb7469ef7739784726d331ae717708db", "Sampled Slice", [], none⟩,
  ⟨cell! "39e9cdf0ad823f61d6935683d0ddfda6", "slice path preview", [(cell! "db45fc9606bbf0e4bec466993c17e3d0", "slice"), (cell! "a364c31e6af2d88378b30efb495a0ef6", "outline"), (cell! "eb9c70f5be9c64b7a8c43339e4984ad1", "hatch")], none⟩,
  ⟨cell! "12a63d0c0df77bd718b36c1f4df74aab", "ideal deposit preview", [(cell! "415c8988c6d9de84c6ffb6f4174360f8", "paths"), (cell! "2eac261dfc9ee00f6e67a2d492866a1c", "extent"), (cell! "ac65489ca22975bcfe93584288221614", "radius"), (cell! "6af249519ef60de3edb83857dd1237c7", "resolution")], none⟩,
  ⟨Layout.mono, "mono text", [(Layout.monoContent, "content"), (Layout.monoTone, "tone")], none⟩,
  ⟨Layout.linkedMono, "linked mono text", [(Layout.monoContent, "content"), (Layout.monoTone, "tone"),
    (Layout.monoAddress, "address")], none⟩,
  ⟨Layout.disclose, "disclose", [(Layout.discloseTitle, "title"), (Layout.discloseBody, "body")], none⟩,
  ⟨LeanData.sourceProjection, "Lean source projection", [(LeanData.sourceProjectionRecord, "declaration")], none⟩]

/-- Whether a function is a type, or makes one. -/
def Function.isType (f : Function) : Bool :=
  ["Nat", "Int", "Float", "ScalarExpr", "FieldExpr", "Text", "Bool", "List", "Function", "Value", "Machining Program", "Point 3D", "Toolpaths", "Sweep Group", "Sweep Review Tree", "Sampled Raster Plan", "Sampled Slice",
    "Material Snapshot", "Material Candidate", "Material Probe Policy", "Material Observation", "Material Selection", "Material Stage", "Material Plan"].contains f.name

def function? (c : CellId) : Option Function := functions.find? (·.id == c)

def named (name : String) : Value := .record (.cons Kinds.name trivial (Value.text name) .nil)

/-- A kind's definition: its name and its fields, in the order its records
show them. -/
def kind (name : String) (fields : List CellId) : Value :=
  Value.ofKind Kinds.def_
    [(Kinds.name, Value.text name), (Kinds.fields, Value.listOf (fields.map .cell))]

/-- The kinds, in the order a new value's offers list them. -/
def kinds : List (CellId × Value) := [
  (Kinds.evaluation, kind "evaluation" [Kinds.expression]),
  (Kinds.valueWrapper, kind "value wrapper" [Kinds.name, Kinds.value]),
  (Kinds.lambda, kind "lambda" [Kinds.name, Kinds.params, Kinds.body]),
  (Kinds.let_, kind "let" [Kinds.binding, Kinds.value, Kinds.body]),
  (Kinds.call, kind "call" [Kinds.function]),
  (Kinds.section_, kind "section" [Kinds.name, Kinds.sectionBody]),
  (Kinds.notebook, kind "notebook" [Kinds.entries]),
  (Kinds.def_, kind "def" [Kinds.name, Kinds.fields, Kinds.projection, Kinds.offers]),
  (Kinds.library, kind "library" [Kinds.name, Kinds.defs, Kinds.functions]),
  (Kinds.startingPoint, kind "starting point" [Kinds.name, Kinds.value]),
  (Kinds.async, kind "async" [Kinds.expression])]

/-- A small editable drawing program, offered by the built-in library. -/
def drawingStart : Value :=
  let canvas := Value.ofKind Kinds.call [
    (Kinds.function, .cell Layout.drawing), (Layout.drawingWidth, Value.u64 300),
    (Layout.drawingHeight, Value.u64 200), (Layout.drawingShapes, .list .nil)]
  Value.ofKind Kinds.startingPoint [
    (Kinds.name, Value.text "drawing"),
    (Kinds.value, Value.ofKind Kinds.evaluation [(Kinds.expression, canvas)])]

def library : Library :=
  kinds ++ [
    (cell! "30862fb61602746611c5743c2cd69817", drawingStart),
    (Kinds.isa, named "isa"), (Kinds.bytes, named "bytes"), (Kinds.name, named "name"),
    (Kinds.text, named "text"), (Kinds.f64, named "f64"), (Kinds.u64, named "u64"), (Kinds.bool, named "bool"),
    (Kinds.fields, named "fields"), (Kinds.defs, named "defs"), (Kinds.functions, named "functions"),
    (Kinds.entries, named "entries"), (Kinds.sectionBody, named "body"),
    (Kinds.params, named "params"), (Kinds.body, named "body"), (Kinds.function, named "function"),
    (Kinds.value, named "value"), (Kinds.expression, named "expression"),
    (Kinds.leanFunction, named "lean function"), (Kinds.type_, named "type"), (Kinds.returns, named "returns"),
    (Kinds.projection, named "projection"), (Kinds.offers, named "offers"), (Kinds.libraries, named "libraries"), (Kinds.staticLibraries, named "static libraries"),
    (Kinds.binding, named "binding"),
    (Kinds.true_, Value.ofKind Kinds.valueWrapper
      [(Kinds.name, Value.text "true"), (Kinds.value, Value.literal Kinds.bool [1])]),
    (Kinds.false_, Value.ofKind Kinds.valueWrapper
      [(Kinds.name, Value.text "false"), (Kinds.value, Value.literal Kinds.bool [0])])]
  ++ functions.flatMap fun f =>
    (f.id, Value.ofKind Kinds.leanFunction
      [(Kinds.name, Value.text f.name),
       (Kinds.params, Value.listOf (f.params.map (.cell ·.1)))])
    :: f.params.map fun (c, n) => (c, named n)

end Progred.Builtin
