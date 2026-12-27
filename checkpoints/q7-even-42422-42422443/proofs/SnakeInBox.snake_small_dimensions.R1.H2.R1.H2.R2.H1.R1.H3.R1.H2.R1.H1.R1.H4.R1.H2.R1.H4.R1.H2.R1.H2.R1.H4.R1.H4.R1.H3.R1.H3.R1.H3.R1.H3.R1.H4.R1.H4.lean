import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s23811 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 98959536390151) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9150404811357684154414) (lf 2751782949) (lf 2751782949)) (node (lf 114362968211596) (lf 1022405085873045518) (lf 114362968211596) (lf 114362968211596)) (node (lf 16040911055) (lf 7969885255928744820796) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 1026920779659116598) (lf 10403045515) (lf 10403045515)) (node (lf 12550856883) (lf 8264979114614571089974) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 137999849750566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 12282159251) (lf 1144034161180262490) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 9371981919621785370682) (lf 16711622809) (lf 16711622809)) (node (lf 8389304349) (lf 6936642381429482881036) (lf 8389304349) (lf 8389304349)) (lf 3326221)) (node (node (lf 10403111055) (lf 1144014369366392860) (lf 10403111055) (lf 10403111055)) (node (lf 1613893) (lf 1117018059967332436) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3408207))) (node (node (node (lf 1597587) (lf 136348502523932) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1008901980485746734) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 124804502257684) (lf 122609439662223) (lf 122609439662223)) (lf 2023669)) (node (node (lf 1140973581) (lf 1026922978548154426) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 1135007169977679926) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 124807320944688) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521933496)) (node (node (lf 10805780631) (lf 1117019160351539302) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 9298122895628379537484) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 6789122472035066576908) (lf 140202833862875) (lf 140202833862875)) (lf 3326231)) (node (node (lf 1318945) (lf 1117004865827602460) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 9298194958719975735382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 7969840199041750106134) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755))) (node (node (node (lf 1171591) (lf 1026916381478387758) (lf 1171591) (lf 1171591)) (node (lf 12617859212) (lf 9298276001523035996206) (lf 12617859212) (lf 12617859212)) (node (lf 14027448465) (lf 1022425977131155478) (lf 14027448465) (lf 14027448465)) (lf 2007157)) (node (node (lf 1204243) (lf 1135019265209892940) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 1022424880169648188) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1024061)) (node (node (lf 14698373275) (lf 918829986595848220) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 1035941170838667342) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 7674566188674247294990) (lf 6510338137) (lf 6510338137)) (lf 3440943)) (node (node (lf 11208532131) (lf 138546787287068) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9298185957018279116896) (lf 13490512069) (lf 13490512069)) (node (lf 16712016041) (lf 999883785980215322) (lf 16712016041) (lf 16712016041)) (lf 3359083))) (node (node (node (lf 1646725) (lf 1026919680147488820) (lf 1646725) (lf 1646725)) (node (lf 1071961176664260750) (lf 8043744285419708792884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 1022418281220735008) (lf 5704933445) (lf 5704933445)) (lf 16443547829)) (node (node (lf 46732801187861) (lf 138547525812308) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 8043744288718243676218) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402715) (lf 1022439174492110918) (lf 8389402715) (lf 8389402715)) (lf 8389599329)) (node (node (lf 2214830093) (lf 963869282075574300) (lf 2214830093) (lf 2214830093)) (node (lf 17114325175) (lf 9372062995410194464846) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 6125012668180596998164) (lf 123710025179345) (lf 123710025179345)) (lf 3178809)) (node (node (lf 8412526037914533249156) (lf 1135030259721961500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 1126030763894587562) (lf 846767993437683750) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 102263641554972) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 8043618181331607306286) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 124804099604494) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040714415) (lf 7969930293024530235454) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 1135007170716205110) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 8043699250522946633782) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022421580158320678) (lf 122610110881991) (lf 122610110881991)) (lf 16577650871)) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 8043708269816829296716) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034767) (lf 8559955859918876213260) (lf 53332690034767) (lf 53332690034767)) (lf 3293455)) (node (node (lf 14966546575) (lf 981886979388424220) (lf 14966546575) (lf 14966546575)) (node (lf 125907840344261) (lf 1144040757645852756) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 999880487445331988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3342673))) (node (node (node (lf 172037) (lf 139647037456412) (lf 172037) (lf 172037)) (node (lf 1532075) (lf 8265105211006091182126) (lf 1532075) (lf 1532075)) (node (lf 8781650092566125265038) (lf 1022424877485293588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007219)) (node (node (lf 2214731789) (lf 1116994971095728186) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 9298122883533751631926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 124807857881136) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1121530463204868280)) (node (node (lf 12416393365) (lf 1144040758115811430) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810909) (lf 9371927886321861476428) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321431) (lf 8191075021639542636556) (lf 15101321431) (lf 15101321431)) (lf 3244321)) (node (node (lf 1297089471455658000) (lf 963883575726948380) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8486466157489704943750) (lf 8412724223781565628506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 6789122479731647971354) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 204817) (lf 1116988374025961518) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 8264961099116549947444) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206729) (lf 1130525562327777302) (lf 15101206729) (lf 15101206729)) (lf 8121131061)) (node (node (lf 3422740499) (lf 1008919575289135182) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 8265060181606887161914) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1130512370872401982) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 33537319477275) (lf 981880382318559260) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 6510338137) (lf 846754799298150414) (lf 6510338137) (lf 6510338137)) (lf 3211569)) (node (node (lf 12013854883) (lf 1117010363385823260) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9298276029010826690656) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 936836688792387616) (lf 892971) (lf 892971)) (lf 3482023))) (node (node (node (lf 1384601) (lf 1135006071204577332) (lf 1384601) (lf 1384601)) (node (lf 1369121227842846736) (lf 9298140896832749518900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48933972254741) (lf 1130507970812559392) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 83572884127876) (lf 1026938371710943318) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289616048152) (lf 8265123232001670463546) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107602973) (lf 1044959922079203408) (lf 6107602973) (lf 6107602973)) (lf 3482023)) (node (node (lf 4093878293) (lf 1035926877187244060) (lf 4093878293) (lf 4093878293)) (node (lf 12685090977) (lf 1117010363385823316) (lf 12685090977) (lf 12685090977)) (node (lf 123709958062288) (lf 7010456383720266088468) (lf 123709958062288) (lf 123709958062288)) (lf 3359035)) (node (node (lf 88858040197222780681601030) (lf 1144039658134208540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 124803965386764) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7010609516003201613862) (lf 1957999) (lf 1957999)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 117653515763717) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 9371783754641110941742) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 1130507969604599822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1949904) (lf 8191327260602071187536) (lf 1949904) (lf 1949904))) (node (node (lf 1171471) (lf 927843786745823290) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 9298077847537477845046) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121032793)) (node (node (lf 5972893719) (lf 1144037459715145824) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 981896874993287244) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701903) (lf 693631311650439180) (lf 69825498701903) (lf 69825498701903)) (lf 3277077)) (node (node (lf 14966841495) (lf 1135009369000722460) (lf 14966841495) (lf 14966841495)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004484) (lf 8191201126827155750932) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424599))) (node (node (node (lf 1220741) (lf 837765197128482862) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 1130525562193559572) (lf 53331750412365) (lf 53331750412365)) (lf 2023603)) (node (node (lf 5436088337) (lf 1144016568860000314) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 8412724203990356328502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 124809468690480) (lf 136904298930391) (lf 136904298930391)) (lf 1007707)) (node (node (lf 14564139161) (lf 1135043454599921784) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 9298185946023162839116) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 5903624714399380570126) (lf 14967070935) (lf 14967070935)) (lf 3227941)) (node (node (lf 15100813465) (lf 1135020364117164060) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 9298185953719744233562) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 7969714100451206758426) (lf 136904835916005) (lf 136904835916005)) (lf 3457381))) (node (node (node (lf 1106053) (lf 1144009971924451374) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 9297996781644673400884) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 1022424877887946778) (lf 5839167571) (lf 5839167571)) (lf 7852564565)) (node (node (lf 12013707411) (lf 1144027564110495822) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9371864826031473524794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1044959920871243838) (lf 122610245066907) (lf 122610245066907)) (lf 1148555360443678942)) (node (node (lf 1946378261) (lf 1116988373152940060) (lf 1946378261) (lf 1946378261)) (node (lf 17114325175) (lf 8265123242996786741326) (lf 17114325175) (lf 17114325175)) (node (lf 794713) (lf 7010609502809062080526) (lf 794713) (lf 794713)) (lf 3375413)) (node (node (lf 10773132748219717271556) (lf 1026940568519524380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638077641) (lf 9298276031209849946212) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 7969876233336327274528) (lf 2056431) (lf 2056431)) (lf 3473779))) (node (node (node (lf 1138699) (lf 837769595309211702) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 9298194940028278063156) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1022435873407041568) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 1237015) (lf 1144031962157006934) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 8412724206189379584058) (lf 12416639129) (lf 12416639129)) (node (lf 6510256205) (lf 5903597691702104670220) (lf 6510256205) (lf 6510256205)) (lf 3178761)) (node (node (lf 12819112091) (lf 837769590141796380) (lf 12819112091) (lf 12819112091)) (node (lf 12752191648) (lf 1117012562409111636) (lf 12752191648) (lf 12752191648)) (node (lf 1013431976446263456) (lf 8559982885914686996500) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522875)) (node (node (lf 127005875314855) (lf 1135043453861691420) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436448781) (lf 1022425976460066828) (lf 5436448781) (lf 5436448781)) (node (lf 8523735119) (lf 8560145025396877279270) (lf 8523735119) (lf 8523735119)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 123151744991239) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 7896134300734210031662) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 1130522263255973902) (lf 122609573945543) (lf 122609573945543)) (lf 974899)) (node (node (lf 13892722831) (lf 981886982274367546) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025196665124454420) (lf 9298086854736732602422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1130525563401519142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238745)) (node (node (lf 3825475609) (lf 1135032459349426276) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 1117004865827668044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 8191048000041778364428) (lf 69825364418639) (lf 69825364418639)) (lf 3211543)) (node (node (lf 999903581619568790) (lf 981896874993221660) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 127008023060679) (lf 8486511197877514797142) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 6125012669280108625942) (lf 57731273252903) (lf 57731273252903)) (lf 3277145))) (node (node (node (lf 122887) (lf 95666437783598) (lf 122887) (lf 122887)) (node (lf 12684976269) (lf 9371954891426951331886) (lf 12684976269) (lf 12684976269)) (node (lf 14027448525) (lf 1130494776001740822) (lf 14027448525) (lf 14027448525)) (lf 1859795)) (node (node (lf 14026940559) (lf 112159246417996) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 9298185933928534933558) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930377) (lf 1022425979412856888) (lf 136904298930377) (lf 136904298930377)) (lf 2056411)) (node (node (lf 12550627475) (lf 1144052852877934716) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9372062994310682837068) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 7010456380421731205134) (lf 17114587351) (lf 17114587351)) (lf 3227943)) (node (node (lf 15100813465) (lf 123151745450012) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 9371981937213971415130) (lf 7047028805) (lf 7047028805)) (node (lf 16712016101) (lf 6789149501329412243482) (lf 16712016101) (lf 16712016101)) (lf 3424615))) (node (node (node (lf 1646727) (lf 927840488210939956) (lf 1646727) (lf 1646727)) (node (lf 131403384938639) (lf 8043708256622689763380) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (lf 16712114405)) (node (node (lf 14161207443) (lf 125353251864660) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1008908577555513402) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 1022439174357893188) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9408965512754617893054)) (node (node (lf 18143888187405) (lf 837768490630152220) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325111) (lf 9298167932724164952142) (lf 12819325111) (lf 12819325111)) (node (lf 794657) (lf 5903633724897170210836) (lf 794657) (lf 794657)) (lf 3408183)) (node (node (lf 15369281699) (lf 1144034160575987740) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 9372081023002843512934) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 8191291205416773091360) (lf 1859755) (lf 1859755)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 981884783251111990) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 9372080995515052818484) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 1022408385884373028) (lf 52232641470487) (lf 52232641470487)) (lf 16712130791)) (node (node (lf 10256777044238889312262) (lf 1117012563281772634) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 9298185936127558189114) (lf 12416622761) (lf 12416622761)) (node (lf 6510190621) (lf 5903624713299868942348) (lf 6510190621) (lf 6510190621)) (lf 3293449)) (node (node (lf 14966595735) (lf 981884780365135900) (lf 14966595735) (lf 14966595735)) (node (lf 14161584323) (lf 1035951066443415636) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 6789122476433113088020) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 8486322021408760414342) (lf 6862999539014284247086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362968260804) (lf 1130525561656688652) (lf 114362968260804) (lf 114362968260804)) (node (lf 2089199) (lf 999903577189630000) (lf 2089199) (lf 2089199)) (lf 138547525812229))))) (node (node (node (node (node (lf 155659) (lf 100064484048924) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9297978763947629002798) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1130491476929937422) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 8191246184813662093372) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 1035927978913873974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388643) (lf 9150422830154240180278) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215052822) (lf 1022418281623388198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17114783927)) (node (node (lf 14429642899) (lf 1026943869269082208) (lf 14429642899) (lf 14429642899)) (node (lf 9150418326558640242840) (lf 9298276008120105762874) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389238813) (lf 7010429357724455305228) (lf 8389238813) (lf 8389238813)) (lf 3162383)) (node (node (lf 12819062935) (lf 918836583665713180) (lf 12819062935) (lf 12819062935)) (node (lf 55531042054213) (lf 1135032458745249876) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8191075026037589147668) (lf 57731139018789) (lf 57731139018789)) (lf 3440975))) (node (node (node (lf 1597603) (lf 138547391594524) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 1135002771931168814) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 828743701940862996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056437)) (node (node (lf 2214731791) (lf 1026922978682372154) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 1144014369366638646) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 138001460478000) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521802424)) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504349) (lf 8265123241897275113548) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321435) (lf 6936696424625011425292) (lf 15101321435) (lf 15101321435)) (lf 3162395)) (node (node (lf 1297054836503805968) (lf 1135019264605519900) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486430125394151096454) (lf 9298276023513268551766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 8191201127926667378710) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139))) (node (node (node (lf 1237127) (lf 1026916381612605486) (lf 1237127) (lf 1237127)) (node (lf 103365502861452) (lf 9372062977818008420398) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027432137) (lf 1130512368188047382) (lf 14027432137) (lf 14027432137)) (lf 8389599349)) (node (node (lf 1543675923) (lf 1135019265344110668) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 9372080996614564446262) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1130511271226540092) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16980590836)) (node (node (lf 981886983751221386) (lf 927837185984806940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964668462) (lf 1135020364117213262) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6510338129) (lf 8191093037137563779086) (lf 6510338129) (lf 6510338129)) (lf 3457327)) (node (node (lf 11476967587) (lf 139646433132572) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9371972933313251541088) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 7010609509406131847194) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391851))) (node (node (node (lf 1253521) (lf 1035926879268028468) (lf 1253521) (lf 1253521)) (node (lf 1071961176664227982) (lf 9298122882434240004148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973385285) (lf 1022420480244023328) (lf 5973385285) (lf 5973385285)) (lf 8523817079)) (node (node (lf 83417800140907063963435012) (lf 139646903238740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511025036863824265240) (lf 8265105217603160948794) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305309) (lf 1130525565549002822) (lf 6510305309) (lf 6510305309)) (lf 211114689265784)) (node (node (lf 4093911069) (lf 981883680853491740) (lf 4093911069) (lf 4093911069)) (node (lf 12819341497) (lf 9372081009808703979598) (lf 12819341497) (lf 12819341497)) (node (lf 123710025179297) (lf 693635709696950292) (lf 123710025179297) (lf 123710025179297)) (lf 3227961)) (node (node (lf 1368103) (lf 1144037459110920220) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1022399588180606988) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 999890383049981990) (lf 8389501029) (lf 8389501029)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 112159246352412) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 8264979110216524578862) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 137998239137806) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040927441) (lf 8191291221909447508030) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758472331) (lf 1144014369836744758) (lf 13758472331) (lf 13758472331)) (node (lf 6863008549520194945170) (lf 8265060179407863906358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 1130507971215212582) (lf 119311441649815) (lf 119311441649815)) (lf 9372063017957162926262)) (node (node (lf 1677910037) (lf 1135030260326170720) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 9298086866831360507980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 5903633720499123699724) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 14966841499) (lf 1008908577555300380) (lf 14966841499) (lf 14966841499)) (node (lf 918844288368394372) (lf 1135043453861691476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 7969822183543728963604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 303109) (lf 303109)) (node (lf 1400971) (lf 9298122879135705120814) (lf 1400971) (lf 1400971)) (node (lf 8781650092016033906830) (lf 1022425976996937748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056439)) (node (node (lf 3288473613) (lf 1135009369605242938) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 8265123229802647207990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 138001997414448) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056315)) (node (node (lf 14563877013) (lf 1144040757645852679) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 8412724216084984234060) (lf 12685107381) (lf 12685107381)) (node (lf 15101321423) (lf 8560009903114404757516) (lf 15101321423) (lf 15101321423)) (lf 3277089)) (node (node (lf 1297089471455625232) (lf 981897974504865820) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1646665) (lf 8486511200076538052698) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6936696432321592819738) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 335889) (lf 1135002772535476270) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 9297978767246163886132) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 1044959918186889238) (lf 15101206673) (lf 15101206673)) (lf 8389566565)) (node (node (lf 5570224147) (lf 1026933973664432206) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 8486421110491804434490) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 972881979761164350) (lf 6376087579) (lf 6376087579)) (lf 8523604031)) (node (node (lf 2214830107) (lf 1008901980485435420) (lf 2214830107) (lf 2214830107)) (node (lf 17114325179) (lf 8412679181188222074958) (lf 17114325179) (lf 17114325179)) (node (lf 6510338129) (lf 936826793187737614) (lf 6510338129) (lf 6510338129)) (lf 3260721)) (node (node (lf 8338730055520019054755) (lf 1135024762163740700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 9372081019704308629600) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 7969822190140798730272) (lf 811051) (lf 811051)) (lf 3359091))) (node (node (node (lf 1646745) (lf 1144013269854748677) (lf 1646745) (lf 1646745)) (node (lf 167129056083984) (lf 9371927873127721943092) (lf 167129056083984) (lf 167129056083984)) (node (lf 5704818709) (lf 1022424878290599968) (lf 5704818709) (lf 5704818709)) (lf 8523800679)) (node (node (lf 810731505810817156) (lf 1135024762768031830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 8486484160886587736122) (lf 12416639157) (lf 12416639157)) (node (lf 8389353549) (lf 1022439175700070488) (lf 8389353549) (lf 8389353549)) (lf 3514795)) (node (node (lf 4093878285) (lf 1116991671687872540) (lf 4093878285) (lf 4093878285)) (node (lf 12752224440) (lf 1135024762163740756) (lf 12752224440) (lf 12752224440)) (node (lf 1013431976446263456) (lf 7674539170375017906196) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 1117019159478976540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996997) (lf 137998104920076) (lf 5167996997) (lf 5167996997)) (node (lf 8523735143) (lf 8191201136722760400934) (lf 8523735143) (lf 8523735143)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 117656804573212) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 918829987132964910) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 1022424877082640398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1900752) (lf 8560289168072744091736) (lf 1900752) (lf 1900752))) (node (node (lf 9961448974183116652550) (lf 102263507550266) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 9371864823832450269238) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 1022435873809694758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121032761)) (node (node (lf 2214797333) (lf 1035953267547095140) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 1008918473160163404) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 6936669403027247153164) (lf 52232909938767) (lf 52232909938767)) (lf 3293461)) (node (node (lf 14966841487) (lf 1144016568389681180) (lf 14966841487) (lf 14966841487)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099005867797004452) (lf 7969849205141493235732) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473751))) (node (node (node (lf 1351813) (lf 837765197262700590) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 9371927869829187059758) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 1044959918052671508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056419)) (node (node (lf 5436219409) (lf 1144016568389681159) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 8486511180285328752694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 138003608223792) (lf 123709622509721) (lf 123709622509721)) (lf 1007675)) (node (node (lf 1269787) (lf 1144050653720461432) (lf 1269787) (lf 1269787)) (node (lf 1548469) (lf 9298194953222417596492) (lf 1548469) (lf 1548469)) (node (lf 14967070927) (lf 8191020979543525720078) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 1319057) (lf 1144027563506122780) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 9371972930014716657754) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 8191075029336124031002) (lf 16712016103) (lf 16712016103)) (lf 3506533))) (node (node (node (lf 1187975) (lf 819754097153851444) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 9371783757939645825076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 1130525562596212762) (lf 6107603027) (lf 6107603027)) (lf 7852564533)) (node (node (lf 14161191059) (lf 119855693643860) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8043708259921224646714) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 1022425980218163268) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1148555360443678910)) (node (node (lf 33537051025421) (lf 1135002771930857500) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 9150566958536455831630) (lf 1564847) (lf 1564847)) (node (lf 6510288929) (lf 8191201123528620867598) (lf 6510288929) (lf 6510288929)) (lf 3424565)) (node (node (lf 10773348921001831055364) (lf 1035947767908483100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 9372081021903331885156) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 7674737335355692335136) (lf 1958091) (lf 1958091)) (lf 3506547))) (node (node (node (lf 1006739467) (lf 918834388467810358) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 9371981916323250487348) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 1022439171941974048) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 10256632912558071889926) (lf 1008926172358901850) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622839) (lf 8486511182484352008250) (lf 16711622839) (lf 16711622839)) (node (lf 8389402709) (lf 639588116121894924) (lf 8389402709) (lf 8389402709)) (lf 3211529)) (node (node (lf 14966595739) (lf 918834384642424860) (lf 14966595739) (lf 14966595739)) (node (lf 12617973920) (lf 1135026961187029076) (lf 12617973920) (lf 12617973920)) (node (lf 123709555343520) (lf 6051252713483388846100) (lf 123709555343520) (lf 123709555343520)) (lf 3162431)) (node (node (lf 127005875364007) (lf 1144050653250650140) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167947789) (lf 1022431474018287628) (lf 5167947789) (lf 5167947789)) (node (lf 8523735087) (lf 999900278654697520) (lf 8523735087) (lf 8523735087)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 123154362794012) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 9298086850338686091310) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 1130525561790906382) (lf 114912858267791) (lf 114912858267791)) (lf 811059)) (node (node (lf 13892968591) (lf 981886982408585274) (lf 13892968591) (lf 13892968591)) (node (lf 101716973740197) (lf 963870381587464246) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753)) (lf 136905641107641)) (node (node (lf 5972959257) (lf 1135032459483644004) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 1135019264605585484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756520526) (lf 8559982881516640485388) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227927)) (node (node (lf 999903581619568782) (lf 1008918473160097820) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 118211393151171) (lf 9298167937122211463254) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 6789122477532624715798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293529))) (node (node (node (lf 188423) (lf 963865986829303854) (lf 188423) (lf 188423)) (node (lf 12684927117) (lf 9298185929530488422446) (lf 12684927117) (lf 12684927117)) (node (lf 114912858316945) (lf 124804636475414) (lf 114912858316945) (lf 114912858316945)) (lf 1859763)) (node (node (lf 10805715085) (lf 1008918475643289676) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 9371972910223507357750) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930329) (lf 1130512370469748792) (lf 136904298930329) (lf 136904298930329)) (lf 2056379)) (node (node (lf 14698111123) (lf 810743593928343580) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 9372081008709192351820) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587343) (lf 8191048001141289992206) (lf 17114587343) (lf 17114587343)) (lf 3260711)) (node (node (lf 15100813457) (lf 125351037141020) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 9298276025712291807322) (lf 5973352521) (lf 5973352521)) (node (lf 15638241449) (lf 7010510430214329516058) (lf 15638241449) (lf 15638241449)) (lf 3457383))) (node (node (node (lf 1187973) (lf 98964972666932) (lf 1187973) (lf 1187973)) (node (lf 855780147877691534) (lf 9298086853637220974644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 1130494776672829472) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 126452763508820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1035930175722389562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1130525565414785092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8523849849)) (node (node (lf 33537319477269) (lf 918833285130780700) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325103) (lf 9371954909019137376334) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 6789077440436839301140) (lf 6510288977) (lf 6510288977)) (lf 3424567)) (node (node (lf 12148088997) (lf 1026943867054456860) (lf 12148088997) (lf 12148088997)) (node (lf 6107553867) (lf 9372081032898448162936) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 8191327234213792120864) (lf 2056395) (lf 2056395)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 1008906381015384118) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 7527109351664846848054) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 124805575999524) (lf 47834326425623) (lf 47834326425623)) (lf 16712130775)) (node (node (lf 118207768879251) (lf 1135026961791287386) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 9371972912422530613306) (lf 12416622745) (lf 12416622745)) (node (lf 8389402653) (lf 6124985642184786214924) (lf 8389402653) (lf 8389402653)) (lf 3326217)) (node (node (lf 12819112079) (lf 1008906378532012060) (lf 12819112079) (lf 12819112079)) (node (lf 13624729795) (lf 1117015860944044116) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 6936696429023057936404) (lf 1892579) (lf 1892579)) (lf 3260741)) (node (node (lf 8486322024707362447494) (lf 9297969756748374245422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 936861435992506508) (lf 1044959917515800588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958095) (lf 7969849224932702535736) (lf 1958095) (lf 1958095)) (lf 95666437472284))))) (node (node (node (node (node (lf 286731) (lf 100064618266652) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 7527109347266800336942) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 1022408384407977998) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 8191327249606954909756) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 1116992772072472630) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 9297996782744185028662) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1130504672680280102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577781975)) (node (node (lf 14429905047) (lf 1026943869403299936) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9372062984415078187066) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 14966546583) (lf 927843783054671900) (lf 14966546583) (lf 14966546583)) (node (lf 55531042086981) (lf 1144039658134208596) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 8560009907512451268628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 138547525812252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433771) (lf 1144009971320127534) (lf 1433771) (lf 1433771)) (node (lf 8191291231262545068174) (lf 1130506870495608852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007267)) (node (node (lf 3288473615) (lf 1035930177802911802) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 8265105215404137693238) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865737) (lf 124807723647024) (lf 66526426865737) (lf 66526426865737)) (lf 9187586568371679461560)) (node (node (lf 14563877015) (lf 1135033558995271782) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 8486484170782192386124) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 7010483400919983849484) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)) (node (node (lf 10625756950164750401552) (lf 1144026463994478620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 9372062999808240975958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 6125039693076896153626) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291))) (node (node (node (lf 1368199) (lf 1035923580733145134) (lf 1368199) (lf 1368199)) (node (lf 12617810060) (lf 9372080992216517935150) (lf 12617810060) (lf 12617810060)) (node (lf 15101206733) (lf 1022435872735952918) (lf 15101206733) (lf 15101206733)) (lf 8121131109)) (node (node (lf 1812111379) (lf 1144026464464650316) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 7600977394952135344186) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 1130522266342981692) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 139105000128700)) (node (node (lf 18143888236565) (lf 95663149137948) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 1144027563506171982) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 6936723447322287325198) (lf 794719) (lf 794719)) (lf 3522863)) (node (node (lf 12013838499) (lf 981902372551442460) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 9298194964217533874272) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 8191201130125690634266) (lf 893027) (lf 893027)) (lf 3457387))) (node (node (node (lf 1384593) (lf 1116991672560844852) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 9371909858729212428340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852466261) (lf 1130506871300915232) (lf 7852466261) (lf 7852466261)) (lf 8121147495)) (node (node (lf 83418980732527781374738436) (lf 139647037456468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94300641405253634983526424) (lf 9298122885732774887482) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6107603021) (lf 1044959921408114758) (lf 6107603021) (lf 6107603021)) (lf 211114555015264)) (node (node (lf 33537050976269) (lf 1008905279020367900) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341473) (lf 981902372551442516) (lf 12819341473) (lf 12819341473)) (node (lf 123710025113761) (lf 6789095454835348815892) (lf 123710025113761) (lf 123710025113761)) (lf 3277113)) (node (node (lf 56628540153895) (lf 1117018059967332380) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7231952430489609371686) (lf 7315693645) (lf 7315693645)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 113258757996572) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 9150422825756193669166) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 1130504671069667342) (lf 52232104501263) (lf 52232104501263)) (node (lf 15973810384) (lf 8191327250706466537534) (lf 15973810384) (lf 15973810384))) (node (node (lf 13758505101) (lf 1144014369970962486) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 8486421108292781178934) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1022424878693253158) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 2214797335) (lf 1135030260460388448) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 9371873843126332932172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 5903651734897633214476) (lf 53332690001999) (lf 53332690001999)) (lf 3195157)) (node (node (lf 12819030159) (lf 1035930175722176540) (lf 12819030159) (lf 12819030159)) (node (lf 1026930679425286276) (lf 1144050653250650196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 8191183112428646236180) (lf 134705812644005) (lf 134705812644005)) (lf 3359063))) (node (node (node (lf 565253) (lf 819750798618968110) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 9371909855430677545006) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 972858890016981012) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 5435957261) (lf 1135009369739460666) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 9150566945342316298294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 124808529051696) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1024123)) (node (node (lf 12416458905) (lf 1144040758250029158) (lf 12416458905) (lf 12416458905)) (node (lf 1548475) (lf 9298167931624653324364) (lf 1548475) (lf 1548475)) (node (lf 17114603743) (lf 999876089398820876) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 10625756950164750401552) (lf 1008919572671741980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899528773) (lf 9298167939321234718810) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 7010483408616565243930) (lf 66527500755045) (lf 66527500755045)) (lf 3375461))) (node (node (node (lf 598033) (lf 1135002772669693998) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 9371765743541136310324) (lf 34637904994319) (lf 34637904994319)) (node (lf 8265082710607389065360) (lf 1022405086678351898) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8389566549)) (node (node (lf 10134659219) (lf 1135020364855738446) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 9150503897146556252218) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586635) (lf 1022435875420307518) (lf 6107586635) (lf 6107586635)) (lf 115457101795695841518534718)) (node (node (lf 15944730714125) (lf 1026916379263352860) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 9298122896727891165262) (lf 12819292335) (lf 12819292335)) (node (lf 6510338081) (lf 999877188910448654) (lf 6510338081) (lf 6510338081)) (lf 3309873)) (node (node (lf 1351717) (lf 1144031961552699420) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 9298194966416557129828) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 8191201133424225517600) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391859))) (node (node (node (lf 1646761) (lf 1144013270325116980) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 9298167918430513791028) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1022425977802244128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523800663)) (node (node (lf 98966046916740) (lf 1135024762902249558) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 9298140900131284402234) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107537437) (lf 1044959922616074328) (lf 6107537437) (lf 6107537437)) (lf 3547567)) (node (node (lf 10805797015) (lf 1135006070465789980) (lf 10805797015) (lf 10805797015)) (node (lf 104466222612640) (lf 1008926169741606996) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709958062240) (lf 7969687075554907602964) (lf 123709958062240) (lf 123709958062240)) (lf 3440955)) (node (node (lf 100616656707747) (lf 1135033558256893980) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436448837) (lf 1022421578413490188) (lf 5436448837) (lf 5436448837)) (node (lf 7449927759) (lf 7305766428382346068006) (lf 7449927759) (lf 7449927759)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 119855827861532) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644899552838074382) (lf 1130511268139532302) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547)) (node (node (lf 9961593089371192508422) (lf 102263641767994) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337380) (lf 927841584434233398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1130522264866586662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8120901689)) (node (node (lf 3825410069) (lf 1035953267681312868) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 1026932871938080844) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 7010456379322219577356) (lf 69825364451415) (lf 69825364451415)) (lf 3326229)) (node (node (lf 855771900466610318) (lf 112155823800348) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 56630687948871) (lf 9298140915524447191126) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044961022799544484) (lf 8191210134026410508308) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490135))) (node (node (node (lf 1613957) (lf 918829990421299246) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8412724199592309817390) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 1022405086409916438) (lf 114912858317001) (lf 114912858317001)) (lf 2056403)) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298167919530025418806) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 127558583386160) (lf 136903762043081) (lf 136903762043081)) (lf 2072827)) (node (node (lf 50031738724379) (lf 1144050653854679160) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 9371981929517390020684) (lf 16980091061) (lf 16980091061)) (node (lf 17114587355) (lf 6125012664882062114830) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 15100813457) (lf 117653516222492) (lf 15100813457) (lf 15100813457)) (node (lf 5436416069) (lf 9150621008329054142554) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 8560009910810986151962) (lf 15638257865) (lf 15638257865)) (lf 3359079))) (node (node (node (lf 1253511) (lf 837768495663366196) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 9150503893848021368884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 1044959918455324698) (lf 6107619411) (lf 6107619411)) (lf 7852433461)) (node (node (lf 10403111059) (lf 123154228576340) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 9298086856935755857978) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1022431477776384068) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1148555360443547838)) (node (node (lf 1946378253) (lf 1144009971319816220) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 794705) (lf 8191210130727875624974) (lf 794705) (lf 794705)) (lf 3522869)) (node (node (lf 10773348927599102173188) (lf 1117012562409111580) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1663051) (lf 9298276032309361573990) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 7969885240535582031904) (lf 1958059) (lf 1958059)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 100064484294710) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 9298276004821570879540) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1130525562998865952) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 10256777027746147745798) (lf 1026940570734198874) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614297257) (lf 9298167921729048674362) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510256157) (lf 8190993956846249820172) (lf 6510256157) (lf 6510256157)) (lf 3227913)) (node (node (lf 10805764239) (lf 927841584031383580) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 1144034160575987796) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 6125039689778361270292) (lf 827491) (lf 827491)) (lf 3350935)) (node (node (lf 6715398561535624495238) (lf 1144052852273938460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 1022435872064864268) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 855787287454646320) (lf 7449731119) (lf 7449731119)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 125353386082332) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 9371873826633658515502) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945487) (lf 1022405086275698708) (lf 122609573945487) (lf 122609573945487)) (lf 679987)) (node (node (lf 7600842263877932630150) (lf 1008908580038639674) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 981884780365381686) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 124806918242352) (lf 53332287348821) (lf 53332287348821)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 1144039658604183652) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 1144026463994544204) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195735) (lf 6125039685380314759180) (lf 123710025195735) (lf 123710025195735)) (lf 3277079)) (node (node (lf 999903581619536014) (lf 1026932871938015260) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 127008023044291) (lf 9371954913417183887446) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 8560036930209727168534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835))) (node (node (node (lf 319495) (lf 1008901982968873006) (lf 319495) (lf 319495)) (node (lf 12617859236) (lf 9371972905825460846638) (lf 12617859236) (lf 12617859236)) (node (lf 14027448521) (lf 137998776008726) (lf 14027448521) (lf 14027448521)) (lf 1728691)) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 9298194941127789690934) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 1022435875017654328) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2072701)) (node (node (lf 12550627467) (lf 819750793317302300) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 981897974504915022) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161194702) (lf 6125039686479826386958) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3309863)) (node (node (lf 2617548835) (lf 126450682986524) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 9372063002007264231514) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 7305658335394219212826) (lf 136904835899593) (lf 136904835899593)) (lf 3506535))) (node (node (node (lf 1253509) (lf 1008905281503756340) (lf 1253509) (lf 1253509)) (node (lf 1071961176664260774) (lf 1008905279020630068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569923) (lf 124805307564064) (lf 14698569923) (lf 14698569923)) (lf 16980549861)) (node (node (lf 1220629) (lf 136348368306260) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1135009369000935482) (lf 1515577) (lf 1515577)) (node (lf 6510305365) (lf 1044959921273897028) (lf 6510305365) (lf 6510305365)) (lf 8523849825)) (node (node (lf 2214830101) (lf 927840484519739420) (lf 2214830101) (lf 2214830101)) (node (lf 17114325179) (lf 9298185947122674466894) (lf 17114325179) (lf 17114325179)) (node (lf 6510288929) (lf 8191029990041315360788) (lf 6510288929) (lf 6510288929)) (lf 3473719)) (node (node (lf 15369314469) (lf 1035951066443415580) (lf 15369314469) (lf 15369314469)) (node (lf 13893214411) (lf 1022395190134030348) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 6789149506826970382372) (lf 2056363) (lf 2056363)) (lf 3449251))) (node (node (node (lf 11476770955) (lf 1008906381149601846) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 7600896327959819272246) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1022424878559035428) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 12282175639) (lf 1135026961925505114) (lf 12282175639) (lf 12282175639)) (node (lf 16711622837) (lf 9150620990736868098106) (lf 16711622837) (lf 16711622837)) (node (lf 8389304397) (lf 666609713886167052) (lf 8389304397) (lf 8389304397)) (lf 3195149)) (node (node (lf 14966595727) (lf 1116992771199516700) (lf 14966595727) (lf 14966595727)) (node (lf 14161600707) (lf 1135030259721961556) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 7010483405318030360596) (lf 1859779) (lf 1859779)) (lf 3342661)) (node (node (lf 8486322024707295297670) (lf 9371756733043346669614) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 1130484879860072462) (lf 114362968260748) (lf 114362968260748)) (node (lf 1958063) (lf 7305793459875714990136) (lf 1958063) (lf 1958063)) (lf 95666571690012))))) (node (node (node (node (node (lf 286739) (lf 102263507337244) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 7600896323561772761134) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 1130494775464869902) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 8191246185913173721150) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887580933094851559428) (lf 1135007170581987382) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 9371783759039157452854) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1130506871703568422) (lf 119311441748119) (lf 119311441748119)) (lf 16577781943)) (node (node (lf 7896026202252887867526) (lf 1035951068523839584) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (lf 3260687)) (node (node (lf 12819062927) (lf 102260219002908) (lf 12819062927) (lf 12819062927)) (node (lf 97926090784102505085681668) (lf 1135033558256894036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 8191102047635353419796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490127))) (node (node (node (lf 106501) (lf 139646903238684) (lf 106501) (lf 106501)) (node (lf 1400995) (lf 8043744282121173909550) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 855765299705135124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007251)) (node (node (lf 5435957263) (lf 1035930177937129530) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 8486466144289054965814) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 138001863180336) (lf 66526426865689) (lf 66526426865689)) (lf 1121531562716496056)) (node (node (lf 10805780629) (lf 1144040757645852677) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 9298140910026889052236) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 7969714092754625363980) (lf 140202833862871) (lf 140202833862871)) (lf 3211553)) (node (node (lf 1297089471455658008) (lf 113255335444508) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 720660605996105754) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1035923580867362862) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1022439171270885398) (lf 14027432081) (lf 14027432081)) (lf 8121131093)) (node (node (lf 1812127763) (lf 963883579015348302) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 7896125300132025040954) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454455960) (lf 1022424880303865918) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16980590780)) (node (node (lf 18143888236557) (lf 963865983540641820) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 8043744299713359953998) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 8191102044336818536462) (lf 6510338081) (lf 6510338081)) (lf 3178801)) (node (node (lf 11476983971) (lf 1008923970718318620) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9371981940512506298464) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 7969849208440028119066) (lf 1007725) (lf 1007725)) (lf 3285391))) (node (node (node (lf 1646737) (lf 1135006071070359604) (lf 1646737) (lf 1646737)) (node (lf 1369121227842846736) (lf 8486484157588052852788) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5973385237) (lf 1022421579755667488) (lf 5973385237) (lf 5973385237)) (lf 8121147479)) (node (node (lf 810731505810817156) (lf 981902375571374166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 9371909862027747311674) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389353557) (lf 1022435876628267088) (lf 8389353557) (lf 8389353557)) (lf 3416479)) (node (node (lf 1946329101) (lf 1026919677798285340) (lf 1946329101) (lf 1946329101)) (node (lf 12819308705) (lf 1008923970718318676) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 6936669407425293664276) (lf 123709622460577) (lf 123709622460577)) (lf 3309881)) (node (node (lf 56628540203047) (lf 1135032458745249820) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 1022405085738827788) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 8560118003799113007142) (lf 8389501005) (lf 8389501005)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 9060384796) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 9297996778346138517550) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 1022421578547707918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1949928) (lf 8191327255104513048646) (lf 1949928) (lf 1949928))) (node (node (lf 918813498284261508) (lf 918836587491065914) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 9150503894947532996662) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 1022425978204897318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 66528306077785)) (node (node (lf 3825410071) (lf 1144037459580928096) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 963882476215369804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 6125012663782550487052) (lf 69825498701911) (lf 69825498701911)) (lf 3227925)) (node (node (lf 14966513807) (lf 1116994970222805020) (lf 14966513807) (lf 14966513807)) (node (lf 1026932878649892996) (lf 1144052852273938516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 7969840197942238478356) (lf 128108474179749) (lf 128108474179749)) (lf 3408215))) (node (node (node (lf 1155205) (lf 819750798753185838) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 9150566940944269787182) (lf 12550791339) (lf 12550791339)) (node (lf 44535523156041) (lf 1022435872601735188) (lf 44535523156041) (lf 44535523156041)) (lf 2023635)) (node (node (lf 3288604689) (lf 1144016568389681157) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 9298140897932261146678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 124809065988144) (lf 123709622509769) (lf 123709622509769)) (lf 1040507)) (node (node (lf 14563942553) (lf 1135043454465704056) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 9371954907919625748556) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099727) (lf 8191201122429109239820) (lf 122610245099727) (lf 122610245099727)) (lf 3195173)) (node (node (lf 1319065) (lf 1117005965339246620) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 9371954915616207143002) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 7674566195271317061658) (lf 15638257893) (lf 15638257893)) (lf 3391845))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971790233646) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 61026184060943) (lf 8264979113515059462196) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 124804904910874) (lf 1728595) (lf 1728595)) (lf 8389566517)) (node (node (lf 10403094675) (lf 1144027563976278094) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298077849736501100602) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1130522266477199422) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 140204310257855)) (node (node (lf 33537051025429) (lf 1035923578652311580) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564855) (lf 9371909873022863589454) (lf 1564855) (lf 1564855)) (node (lf 6510288977) (lf 8191183109130111352846) (lf 6510288977) (lf 6510288977)) (lf 3309875)) (node (node (lf 55528894308389) (lf 1008926169741606940) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 9371981942711529554020) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 8191210140623480274976) (lf 1958115) (lf 1958115)) (lf 3424627))) (node (node (node (lf 7379454317793767374980) (lf 837769595174993974) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 9298185932829023305780) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1022431475360464928) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 98966248267908) (lf 1144031962022789206) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416639145) (lf 9371927876426256826426) (lf 12416639145) (lf 12416639145)) (node (lf 8389353501) (lf 1044959923018727518) (lf 8389353501) (lf 8389353501)) (lf 3383707)) (node (node (lf 10805797007) (lf 1144013269854748700) (lf 10805797007) (lf 10805797007)) (node (lf 12752224416) (lf 1026940568519524436) (lf 12752224416) (lf 12752224416)) (node (lf 123709957996704) (lf 8191048004439824875540) (lf 123709957996704) (lf 123709957996704)) (lf 3473723)) (node (node (lf 100617059377319) (lf 1144040757645852700) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315529805) (lf 1022424876948422668) (lf 7315529805) (lf 7315529805)) (node (lf 7449927727) (lf 8191210143922015158310) (lf 7449927727) (lf 7449927727)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 123154228576284) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 1130512367651176462) (lf 114912858300615) (lf 114912858300615)) (lf 974931)) (node (node (lf 11745239183) (lf 963872583899070522) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 8265069186607118663734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1022439172344627238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113643491687329514818043960)) (node (node (lf 5972893717) (lf 1117018060839911524) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 1035940071327039564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 7969687071156861091852) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 999887088542466190) (lf 963882476215304220) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98530627489893313900199942) (lf 9371927891819419615318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 8191327227616722354196) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178841))) (node (node (node (lf 1105927) (lf 927837189810274350) (lf 1105927) (lf 1105927)) (node (lf 11476967565) (lf 9298167915131978907694) (lf 11476967565) (lf 11476967565)) (node (lf 123709085573325) (lf 1022408384944848918) (lf 123709085573325) (lf 123709085573325)) (lf 2056371)) (node (node (lf 10805715087) (lf 112159112200268) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 9371954895824997842998) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043033) (lf 1022424879901212728) (lf 136903762043033) (lf 136903762043033)) (lf 2089211)) (node (node (lf 10404368996933625331722) (lf 1144052852743716988) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 2072765) (lf 9298276018015710412876) (lf 2072765) (lf 2072765)) (node (lf 14967038159) (lf 693632411162066958) (lf 14967038159) (lf 14967038159)) (lf 3211559)) (node (node (lf 1843361) (lf 119852807913500) (lf 1843361) (lf 1843361)) (node (lf 5973286981) (lf 9298194960918998990938) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 747682203760377882) (lf 15638257833) (lf 15638257833)) (lf 3408231))) (node (node (node (lf 1384583) (lf 918833288956182580) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (lf 16980582645)) (node (node (lf 12013723795) (lf 123154362794068) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 981886979388637242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 1022435875822960708) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1148555359906676926)) (node (node (lf 4093878299) (lf 819754091852234780) (lf 4093878299) (lf 4093878299)) (node (lf 2089151) (lf 9371927887421373104206) (lf 2089151) (lf 2089151)) (node (lf 6510223393) (lf 8191327224318187470862) (lf 6510223393) (lf 6510223393)) (lf 3359031)) (node (node (lf 12148056227) (lf 1135026961187029020) (lf 12148056227) (lf 12148056227)) (node (lf 5302231115) (lf 9372063008604333998182) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 7969930276531855818784) (lf 1859787) (lf 1859787)) (lf 3375481))) (node (node (node (lf 1812062219) (lf 963870384875814966) (lf 1812062219) (lf 1812062219)) (node (lf 92484965266054652776169490) (lf 9372062981116543303732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232641470535) (lf 1044959918857977888) (lf 52232641470535) (lf 52232641470535)) (lf 17114800375)) (node (node (lf 84023517546404981246148614) (lf 1026940570868416602) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297241) (lf 9371954898024021098554) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389402701) (lf 5682263784414951669772) (lf 8389402701) (lf 8389402701)) (lf 3260681)) (node (node (lf 12819112087) (lf 100061195714588) (lf 12819112087) (lf 12819112087)) (node (lf 13356277955) (lf 1026943867054456916) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 720657307461222420) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 6715425586424339398702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 1022439170599796748) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 999902477677985840) (lf 1958119) (lf 1958119)) (lf 3277185)))) (node (node (node (node (lf 1335443) (lf 126452897726492) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 981880382318870574) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609439695047) (lf 1022408384810631188) (lf 122609439695047) (lf 122609439695047)) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 1008908580172857402) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 1008906378532257846) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426882133) (lf 138001057775664) (lf 66526426882133) (lf 66526426882133)) (lf 1121531563521933528)) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 8265105227498765598796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195727) (lf 720652909414711308) (lf 123710025195727) (lf 123710025195727)) (lf 3293463)) (node (node (lf 999903581216882830) (lf 1035940071326973980) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127008023109831) (lf 9298185951520720978006) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 7305757412386998288406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440987))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 581639) (lf 581639)) (node (lf 11409850508) (lf 9298194936729743179822) (lf 11409850508) (lf 11409850508)) (node (lf 15101206735) (lf 1022424877619511318) (lf 15101206735) (lf 15101206735)) (lf 9224480056518695862450)) (node (node (lf 14027071633) (lf 1117004866700378188) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680279) (lf 9298276005921082507318) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008925627905540248) (lf 1130525564609478712) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1024117)) (node (node (lf 14698111115) (lf 837765192095219740) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 1008919572671791182) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 720654008926339086) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 3422904355) (lf 136347495596060) (lf 3422904355) (lf 3422904355)) (node (lf 7047159881) (lf 9372081016405773746266) (lf 7047159881) (lf 7047159881)) (node (lf 16712016073) (lf 855768595756875802) (lf 16712016073) (lf 16712016073)) (lf 3539303))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 1135006070466052148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569875) (lf 137999447097376) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 29139004465171) (lf 138547391594580) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813337) (lf 1144016568389894202) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510305357) (lf 1022435875957178438) (lf 6510305357) (lf 6510305357)) (lf 8523817057)) (node (node (lf 33537319477261) (lf 98961684070428) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819292335) (lf 9298276019115222040654) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 5903651739295679725588) (lf 6510223393) (lf 6510223393)) (lf 3522871)) (node (node (lf 15369412773) (lf 1117015860944044060) (lf 15369412773) (lf 15369412773)) (node (lf 13758980291) (lf 1130481581190922252) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 999889283538354212) (lf 1663147) (lf 1663147)) (lf 3473785))) (node (node (node (lf 13624254603) (lf 1026920779524898870) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 8043618185729653817398) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 124805710217254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783975)) (node (node (lf 14429659287) (lf 1144034161046044762) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9298194943326812946490) (lf 16711622825) (lf 16711622825)) (node (lf 5704884253) (lf 6789068428839538032652) (lf 5704884253) (lf 5704884253)) (lf 3244301)) (node (node (lf 14966841505) (lf 1135007169977434140) (lf 14966841505) (lf 14966841505)) (node (lf 8338874188302428700867) (lf 1144037459110920276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 1384489) (lf 8264961095818015064110) (lf 1384489) (lf 1384489)) (node (lf 112713499443340) (lf 1130485979371716622) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718439) (lf 8191327247407931654200) (lf 17114718439) (lf 17114718439)) (lf 98964972404764))))))
set_option maxRecDepth 524288 in
private def p23811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae435b8a35177e2d8c2898ba6946b28d47668b94946b145428c8b54922b3a343664881867e2202482ceb90edd240e19d8ac291ef19c423f8e850b3523d63f286fc917b0cfc50148a3888a230c27288e09103079c64541a18ba23b3c43085d10342170430748618c56174431185bf0c1a210e1e7869e8343068447b88bd0bba174435d86110c1e16cc34e89051086240c17e88610b922284192885e90c3228c1928860908717742e88cc505e623d47288c87146a010448a888104be079c4214a35998a17247368035184a330c23488d891eb1adc05f844b18ca23d42ae8bc2920b177448c891b00de240e05e8240919702fc03741a1917a23dc311862b0d4217042df85d10c22240c46581a106e5240e48c891b00de02fc1b948f7917a0c0431586230d4604bc1b948cb8c4618ac35085bf0b821a8c35c86b71196112c47a8a3d176523d636e890291971ae435b8ed311ea1b7446584b10ace158463a843f120922f6311862b117a1a842df85c10d463b4459886b90d6e23dc5d98a35147b13845e14a358d6e174425d8ed3123f112c30848f78c4618ac35085bf0b821a8c35c85d10dba184448f8903089623d42738ed891eb23dc47a806e920b145428b8b4a92071ae44818905175201bc22384eb1655247e35c84bb1752139c5bb48cb9206241403748bd9da22cc476b821d0b7e16cc34e8301117a1ae435585dd0ba21aec1b182f30c22247c36e8a351ca63b7c12e88f51142244c481887f10820cf411181e7119528d62ee85d10d76014c22580b9156209846518c1103f628d41258c8a923f1adc2ee85d1123e3b4c22580b9178609842ae81fb147a30646678251192922f61808ed70b7e08747688b310d6e17742e886bb06c60da41798c690c2222f457d8ed3157602e419d8261147922f663482f30d721aec36e8ab1088a112c76a88f509d622f2558caf1067a2ac2771c72f0de53b866038c81049a322a465c66b0bd6111421f88bd1196179c1ec86e69dbf17442ee825d00de3b5402088431dbb328c645824b18213b6e71487589dab1adc1808ed30d76172476a88a3067e210a76ccb6f16ee13ac2228b149daf17443074ed58bba1744731806f04cb010413247318faa1cc2769c91d123e01ba768c5d11d9f16e43074ecb817201ba598c6b91762279c59884e317812cc635c8bb113ce3b2c2768b309d9b145c5a64ecb8ba23b2622286109d8f17f41304ec5861e3afc2674ec388ae0df41d04ec19d6e13642f0845f08ba08ac11380249d7f1dc43bb87a49d7b1adc33f85ff0da51e463ee87908f0f1eac3c34ebb8eee1dc23aec75d1d731f243dd4e218a5a3882741c5cd1d061dba740c6b3067a3a02743c5771d0d3ade2eb863909b13ad61ca859a9d671aec1408345063d3ac61e6806e9c3f1aec70e831d1c3e0a1c1448e908e471f8c3914eaf8e561bde37b804e9c3b1aec2ef8233046a38723b1c7d50ec51e6e3cd87678f4e1d9a756c45509013a7635d8e9c9d5717f43084ea5865e3a92754c7c50b993a9e2fc86d09d4b1aec3634ea387c63a5a747c6bb0c7a0a1c1448e8f09b53a862338e0c9d3f026c2134e9d86ba3a6e2fc86d69d331aec18b86290d890d6635d828106b1130624e8480897b12f403584c0892f1a2408282da885310fc2144491892e18bc2484e978bf617822cfc5770b3d39961ee8e649d2b1a0436847c18af615fc0fb46ef8dde1f042e64e938a5215c23d1c5ab0c1d1bae37587a29d230f9c747c3e5004938e671c879c9d1b3a2c3f747c38afa15fc012473f88ae14c426d46e98d12041416a46e78aee17343e186e70e7e1edc3f682550b3e1034366440b8aee1dac3b786e70dd21cfc3db87c504aa102c2cf47458c7a1262205c40b0b991bb637687448e831d04745c7dd0f71388e71185cc9d130cdc7264e87872a167a742c7bb0f921e4a741c7c90f890d661ac83169c6b38d43664e8184ea0c2a73fc22304ea0c4a73ec4570d1214c408284988e871f243a14e7b83ea180c0fc4e7985ce013c3b286f78f8e1bda73bc37707450ace019821303820782154c2a90c520aca73ac70d1ce71f943934e7188ae1352068c0d301a218fa737c27b062d386613c82d49bab1a1c70c4dd39ba637541d78dd69ba70ec41dd8dd29cdb00c4094806e9cd7086c2e14e69808a089411381f6883f107c1bd83a09ccf0f041e183f89ccb1aec11485e09cc7011410a806e81cf033c0734e61841a0b8a72fc0cf0252039a72ec2251cb70f842f04e59808e0f1c0374e57819e0a84073472f8fca1cba728c0451ca139561098045038207e2729c045042a39460fc800d00dd393e114823c9c9b1ad432e86c48b930bfc180806e8b8b17142e48e4b8c3e0c2c724c7cf0fba1db2723c1411c6f0d2471b4e45819a03b2721c063097d3906228849d08fd38fe09d813f0049389622b86b91c4a136c1f283a29c7b1fac3b441ed85060bbc0f682d29c7706bc07e819c9c731b9c3f64e1b9c36136a71bc6bb04520cb418d4e359c560c3a719c5790b2138c635c83e109b138be17e82ac8a5f1ae422b852f07c6134a716c6b908ae14bc1f184da9c571fb4714c7e70ed5389e138830a9c4b0f8c22b84da9c471f9c3e14e218d6e0d5c36b47e98fd61fa270fc4d90c7a0c7270ec4d91c37117422f80249c3315ec30181f30b51385e1bd83a89c2b14341eb8395081d) (q (ReplayFast.packedGroup 6 0x16cc49185ef0b5600d42c889190aea00bc019823f048a0884114832111561acc1388883110e19cc0f3833b0b3a24141854b498baa18425a3c7430edd2c8e724861e9563173c3074a3d8bf610fc30648e785e60d1416948c78bf21b4a453c2f3112f0d3c169488385e622061a7837090e321c4307487d8bee183a43bc60f005e00cc438c5d5047d218601980351bba379c2c18de490bb17dc2d148478a723a9a41fc5f90c1d20ee2fe860e906f0bcc33e86a08b2315e42c847b9805e00cc12283210666219c11f86af044208a4455833f0d9a09c43f68e29061517763dc87dd0f05164632c85b90b2106460c8802f0066177411f47b18f921ec22e8c86d0dba21720c8c5d103221842419c5eb0b351bd63ea86f5009d20be0278ee303a11f36091806e8f2f1e5c38bc7e30e2d1aae25d806e8c571f9c3e6861e83430e5447b41918342064476b85b30b821604430862b0bba188c35586a3118e239c00a82fd05e607844178363047920be2e880450bba010412f86bb105e229c423888306763b72417c635008618ac02384950ba201142ee804104be1adc35d883b10e22144419883f105e0cf441b48718ba201142ee804104be18d4021862b008e125441d86b70d763b840f3888d10e221f419f8837887e333c41b8cc89077011435b86bb11e2225c43b88811075239e31586230b921a8a3f2c1a515621c6a386c7e50e1920de2e880410bba097c0218475072a30f45ff8c39049620da463c8c70321232639481aa835b1ca40d646ab8d56231e225844711911aae34e85b30b8217742e886ab0976158421f84b1176639640218041008a097c59188c7187a31245ff8c430496103441b48c78082239c60b88c71835239e59180430c5618dc02282d70ba21774020825f11ce231c65f8a3d1965231e23e88c691cf010c3158637008a0b5c2e885dd0082097c6558a3d1975231e35c86b7118e23c428b88e6964701140208043180e30e46488c9908fa1034463487d90fa1b7444646ab8bc61aac464c6fd0d722324480cb6d09fa2c8a464c6b90d6e13dc36e8b288dfb138427584e716251aae35c86b70d5618dc31585dd0ba21aec21c86fd0086010402282d704be232447986dd120128f615e824b105d232641f84e112222424464889f10fa0cfc2f9866b07b6088c0f386e6907f214436e883e917b030c07a46fd8d721adc03784b70a7a0e9c37e8ce3117a28f436e8b9717720e545ab4a3d97562d441ca8b90917b138445e84e7167d22f645e84e716cd22f61ca84e716f11bf635b86fd1147228c28385090a162d3a451c8a316b6144c5ce48a38a2a145c5a446fd8d721adc37e8baf0fef2d4428c8b908dfb1ae435b86e30dcb2e5c2868b568dc7143c2888b4683233b5c2d985c10b56068443085d10c2222f40c8424f849e1b8c59684e516f91b8e26e84df1635093e5d68b2709e22dca0c8cba906a618ac31186a30ba2177431b86ab0d6e1ae45a588a3176616041278191017201bc08484b7025e04ac37185450d721adc5e58bad0a2a2e6a371c6e3087210741c78c751862336c2ac846b16f91b8e05c86b90d6e0274226853d00e201e404083e91966314c63a8c3117f202bc0a280290112068c2edce730df9093e5d98a31146e137451141918c56188c3518ba90ba2177431b86ab0d6e1ae45a588a30dc62ecc2c0868d049e176c51e806f013e02f405f8441088e1b941258c9f196614f40c88489187a0e3c15e87f68dcb00f435c86b70d1a300c6068c1b17be0464102853d004e06442448bff071e305c15e86e5182928f601e86b90d6e18dc315868d021212dc097812502560b5c51e8c03181a302c5ff8c1b17fa02bc10282bd0a7a10640148abd1552305c1c98e78947b1ae435b824b193e317c6598c3d014614f420c82bd08720e3c3fb45db8c56188c35186b90bb6174435d850517d628f4220842b00de0e940978125003a00840a1819697d72ecc25b806f017a02fc223838f1832092c62f8ca718222faa60ccc0317be3054608c54d07e62cb23fbc03d193e317c6538cab040a046401686e5875a39e2371c34f03f5093e31586230d4617442ee86370d561adc35c8b4b11461a346428c81180e083412780a50dca1fdc37146e5976615d435c86ab0dca2eb45db866b0b3a1ee43ee87ef0a8a1b32372cbb30d561a343728bc5183201bc05f8c10983304bc608c55918b52ece25d8915889601ba372c0a50aea19ac2ce87b90fba1fbc366850b0dca1fde3fb87c70e9609aa451c5750086010402288fd1272249412f82d7114617ac335884d111224340f3850b122a16725d4c62b0c461a8c5a585dd0ba2328c1b8812f017e01bc020804504c23044645824b10992d2e19c8ba9169601bc097837096970ce405f8370917b1744308886116960bcc5d483390bba174445e82610172172245ec6b70d7622f45d98b070682283a5d9c33d0676291245ec6b70d762a1445e8ac297530ce435b86370c561aec0218045127222b416d833d11112d2e76b869d0ba216cc2e081a10b0221842ee82fd06020bcc5a585c91cc6010400a89251112097c0f0884d047a079c1b18c8a9697174430885dd017a02fc22580b9048208fc1b182b3194609746678c8b18d230442ae824b146d2cc6138827514951d6e3ee875a9657194c578c7dd0f9e187a381c7e30e052ac63ea8728947b) (ReplayFast.packedGroup 6 0x1adc36846d98d6e1b620fdc04503f5135e35c84d689ab1ae426a431f8d760c7a26dc6b909b5134e35c84d289b31ae426c408f805e023a0e5c57f03950dfe2be837e81db00c407640e9806203a204ec041013916a62bd85a890df00c472241078086041a075c03101d503be01880ee8b2715e42c945a78af6169a2d2c57b0b49168e2bd85a28b4315ec2d041e1806607821c5c03507150e3601a838c871f00d41c743178d760c5a18cc6bb06310c6e35d831a863b1aec18e45958af216522cbc5790b2d1b1e35a86c68d8b1ad436246c38d6a1b0a41ec6ad10791da6019876890af1ae475b47c1808a1f021bec3a50afa0df431f445b8c7e036c041445988b2116c01240838bb2175c04187c2882f089405c80bd04be395411f437b882e0dec1d148458c4a18b434f48418082011412f483d8d621acc57648358cb216e434f46a98d5220b60238490900715fc2ec81e1047d1ffe2ba857717990bde335866d17410bd617b82f48f9f1f3c288850f16991f3e5ac851917351f1633d84930c4e1a8a3ddc5f30bd628fa354c67b0922124c1be83a28d4f1a9c31086a88d5712e435544cd899a268c58d84e9164d1ee62fd83dd084d0bd617a806e8ed705740b08d068ed3015c00a81e08dcf34940b38d7c8ba315cc0b985688b9b34ec699814d19e9133626684ff09da2dca266c9c109ca275a23bc5fb08721842230c5fb088218421f5c5fb0b7e10f4306400f972e00c40198b4f001d01462bb85ef0ce63042007c1910ed6200c60a800f00a217420d0c67d114d01460178033047e17543ff8611088a140c42b400f8322200c3b58c030c9e305460b86ad006a1644017803300be003c42088a1123a09c443b823f067e17cc5a585ab1cd22ffc489876f0eda1dc42bb866b0f921f743bb87bb0f9e1fd42ce859b0c3e1b340f3847710fe23a433e82f3020a0b62007c64f182a305c356802f00a20034019805f0aea178c00782b504de07d45fc81a11062213c4228877047e0cf42f585ab0442175418586110ed21dbc36e87eb0f9220f43d687c5088a16142e683eb1069068660b81a106760d0445841a180a2017c00682b503ea2fe413785e30aea193c60b86ad005e00cc3dc866f0be621dc11f85ab044217542ef89070c2210fc22286e717fe1da43b7876d0ee21fac3e487dd0eee1eb43e287cf0fea16142e6861f0d9a113c26684610a0a134c469400f982a00bc019805f001e20b4427823f0cfa0bcc5a585d51cd20dc430882d30c521a8c2b386dd1079003e2ba8c15182e00bc028800f0066017c030887310de0cfc445867d05e621dc11f8883169616ac2ea85df1cd206dc49482d9114e17bc082817902da05d4314863d074a23bc26d86a3085623fc24d88cf08aa228c0d0486f982a21bc44888b090e7178c2ba864f182a305c356802f006600d43dc85f310ee08fc2d582210bbe22745ff87690ede1b743f587c90f5a1f142c285cd07d60ffc439888f1175227660b886f11232274447c2f310b306dc1b848038ed6305c60186ad006a1644028800d00be0ce440182b503ea2fe4447882b10be215443185750bc6088c13a830b03ce19cc2f7876f08161f244488858911f1dac601888f100522463dd85fb0f461672447c05100be003415a81f517f20ce460b86ad006a164444788411142244c5ff857703ce19cc2f7876f10ee1f242d587bb0b39223e0178033006a223c11f85df0ff6140c5f5488f8bc615d4137864f00a2017c00682b503ea2fe419c8c170d5a00bc01983570f7219bc2f98877047e16ac11085d50c22241c222843f0dce2ffc3b4876f0eda1fac3e487dd0f5a1f143e785850b9a187c1f58461116d1b9e2f9866f114a223c44881e707ae1b9a483c5f30cde15d4356889d17fe1dbc36e87c9120e1eec608c1e70b39227636e889c980700bc01983210489200e60b880318060d3c4294c038672305c35680350b2200bc019864f10ee08fc2d58221069e21bc43f882d17fe15d42f185f30ed21dbc3f587c90f5a1f142c285cd07d6300a243c627090e1a8a401c80310da0d44429480386721ee41a888030a06300e6088c028f7300d42c8891d10ee2d2c2d587b91251305e019802f182d304660888729833192c2f185750f5a1d442c5846b05312fe62bd8bf8982f08a411f4c158cee231a608c02f006a3036222840098170e546704c079b4e35dc0a68d1e885317ec2144c03900613ec43d4bff8446389a5fecda51a3a05346ba4bf98b6619e442e4beb87fe20d25efc5fb175310fc3084b4b8b6621f23c2c7c90f09248e4258d23029a36aa425c14502b2344a3dcc5e30aea193c356802f006a22c43dc884f044609c418583d50ed21fac3d6858507d60ffc46247b99162213c1118271061617bc741476b972e2d2c43b85b300a2003402f884b03ee1daa145c28b0c7d1dae43b85b3124617bc2d580350b2224642ba803100661ee4443867303ce16743db87e70ed62ea4433865b05fa0aa4157827b064209b445588eb8d66088c4754ba9805e00cc137823f048a0884114832111561acc475c33b06151ee643b85b3124617bc0178033032219f41798ba905a60b6431486a3047e175430886d30ace24dc485866b0f72041428788ea975300bc019836504892d2e5a58b97805e00cc5abc225047d2d2e425803100662d2c4338b4f85fa0ccc1544b4b90ee))) (q (ReplayFast.packedGroup 6 0xd241b84ef58ff61ff477c844b08923bdc0dc856c9283111477a89409df315c40dc81bb1dee16fc3094ef78b9201bc2e086a69deb13f44a24ef38db62542778c01f03c13bae2fb85b30c193b562fc8ee098a73b544aa852d0a6a252c4a484e118a6254a76aceeb0a463b544a44eef83160dba776c1b706dd3b5676a89449dd73b8c4a54ee98c26112c2b084490b921a9a773c4450c253b96222860c8fcf15dc3f34ee38dbe1b744a88953065e195c36244d18c7a134470e831e9dc30d2c3694e8f89b60f9c74741ad8dea06b276fc14106313b761f0873e9db30f8c2114ed78a3a309276ac4e71da7254c768c3370d8d3b364aa8ec78bf23882762c1b1096615c245bc5f9116d3b0e16e88588e9f1ea43a74ec18a421b421c7c3cd071d3ade1ca8e069d6b3adc75a89529d6f19344a24eb59d6a338c49d4eb58caa2512758c1c103e93abe31882aa9d53077c11e46a58c5e1a923afc05103ce1efc3af82c89d4f1704007806e81f7007c00c80fb08b13a6e0688e7e9d2b09440f44e85820e036406b863e87f7174c1fd4e8381c60b8c3b387128e2b0eb41ba80e50e2a0e1a73fc12701d1096612c8cc49cf7048c10a82cf060539e638b80f29cef03140a280e481d70a840754e7380c61312738c0f3000e07a2737c3c7074d1df62e983fc8e2b1df438a4e69825e131272fc3b30de9395e13c8e1a9ca71a0c36a47458d1204143a284968b471a1c30181f30b450fd62ef823c85b30fd42f042d185b218c41684e51822e030c23a80f69c93106c04e4017802e01ba722ceb90e9d1c3e38787048b1b16340f04e3b819e03a22c7c58f071938d603d808e9c5f039438587170fa5389e03e80bd011d38961f1853309b5386e33e82d29c2f00d47584e158a16289a6e4c0a501463722709c07701291dd605880a71a7d1c863ba872088b311642494dff81b600926f3c1bd03a1379609580ee9bbb08a418d4da58be61b3267ac0e1052d333e2f2858a8c0319f432d8cce873f1804342839f0b41186630c86cc98870cb46214c5386960cbc62986c499c7197c19a86c499b70a0c0fb4ccf85da1a8a664c22504c1331611285e099870bcc351458b870a162a20ac3db0bea105265fc6850c7d32ee2d580509967079c1624cab8cee1b52653c0790049169e32c85a6990b19e464c4347868e3212651c67b1931327e24f84809933196c17e86a2992b175460d4c918ce61d760f380510eba0b12645c5770ce62bc2643c235063532161178c1a99033abc0d14c7580da01a426344c188a21302634c65b1c5d31962ef824098bf09d41864c5b842a07ea629c6210c521b4c2ea83168faf11443eb4c4983be165a621c229062d30f61148c1a9873075c11e4c31825a01ba612c3e109a5306e195889086f30de41c54c178cfe17fc3684c15817209822d3c6790b621a7c350849b05fe11fc1c885a10b4e229c0e0859298230ddc1d04c0387a616825ffc21703e9013e1c3877d009d1f5e24f847e8f1b1e343eb4389871238ca5f5c62b0fd92ece1308263045a07e25a7c12901d51be637c874d04d12c9e2d688e78bca239a48ec91d1bfd1bc638b86f08fbb19dc36846078ce21fc43f78eb90f221f4423f85ab09361a9a1aac3550c0e1b5a218c4310fb924763498e1292271be43a6826a920f147447bc45709a5239e1c285848627088c18948bd8f061e4423f440b8bea102a425c6b91d81211e3598ec4900715e440148338aee23da3f5c4491765171e35c8e1a8b8b171c2e247e78ce23ad23f1c0471c491f762f68e14890f18bc24347db82b6212a3eac6b317fd1f4e01d88bc8fa315dc41947cb8d6e211a3e4c28111cd1f1e19d8e7e8f6b04a472b47af869e38ea187c6b3061d16162ba858481c700a4071459b8aee166a0e9c02b03a5074601581d0870f00b41c34087804e021a044c027011103de01d80f681eb00ec07a40f9807603e2079c03b01e5024e01c8092812b00e404a41eb807a07aa0f4c03d03d1075601581d481cb00a40724397807e0e5a2cec5770b391eae3f387ae8df71fac37d478d8fd61ed23bfc7eb0f191d5e3f587568ef71f1c3bd473b8f8e1cea399c7c70e651d2e3e3874a8e0f1f1c38347778f8e1dfa39cc7d50e711c6e3ea871a8e1f1f54387475f8eee1d7a3aac7770ea91e563d587948f171eac3c547a98f923aa23d3c7dd0fb51d4e3ee87528eeb1dd43d4477d8eea1df23c4c7750f1109de3d382768e9b1e9c3a6473d8f4e1cf239ac7a70e691dce3f187728c3f1f4c30f474f8fa2187a37dc7cb0c3d09de3a78276809f1bec02746f98df2013a379c6f3009d1bc6378804e91df0cfc2f986af026a088c71a47718ee21ddc3fa86cc8f3b1fb43f3879d099d0c2e359830a86271acc189430d8d660c32188c6b306211b3635786cc899f1ac426745878aea161a2c4c5750b11162e2ba858a86f7011c1bd48c78d6e305242ec6b7118d1ee62bd885c8d6b10e43dc41918d6a0642474c0471d85234e1128ec6919f1adc74d48bb8d6e3a9a45bc6b71d29229e0228e7a914b011c73b473f8d721cfa44ec6b91ce1224635d8e6e883f011c20f488f8062397a073c03101cd07d602281f483ef01140fb41f9808a07e20fec04503f90e9602383a48753011c1d443a3808e0e8a1d0c04707410e9e02383a690e7011c70b46d58d6e1b52369c6b70da51b5e35b86d68da3) (q (ReplayFast.packedGroup 6 0x6dc1f088d511ae1ad47c4499b836e278c35a86db13bd1ad6317862703663e1435185bf0b9108d623283e10469119620389b9089f13f44cd44078a061404589423591ee08d44dc85031f062c4a11ac50109fa3e0c4cd41ed8d7206dc0d7890b13c22df448684ff165a0f847be88f71f122e6c313844f0c7a18bc31c8e9b03da14140b981790a6a14cc2688bcb16b22bd42f88f830cda08d455a82d506d20bcc1758bc914da127c19180e11b1d08d63578275067a1b343f78235184e364c2328af0846b05442338dc683db1ae40db89e116fa13fc59683e11f1218e431786271d36117422f863d11ee3df4486890b035e06cc26b823502de04fc57a80251f06101c03781ed156a217435a8bcb067a3a846ca46b590ba1ad4212c7cf1795101e0db89e109fe2cb4221806d0c5e06dc5cd89e109fe2cb448681af0366399c1fc84251c2e2d647c28bc9093e101c3e786d51795101e6ab8e11080e383a48ec1b7035e3dfc27c84fb09ea2dcc46f88e116361ae41f088f716d63e24313862f0c72117c22e8e9b1eb6135c09f80251f0605bc27a84f909f62c6c48e86b51685247627a84f909f62c6c2868f8b1f0a2e2c2508d9702d238141b4891c9f1718f447088df035e06cc7c5806f1c2e0f441fc4f8b8436085c11381ca9eb71ae41f08f890c7218bc3138e9b0c7a23dc5b58f7d11c2237c0db81af036614140be81790a6a14cc2688b8f16862b7433685f11f063e340378f8b0b56087410d821705aa0abc5508a5f067a0c8c36687f10fda3ae471487e70faa2e1c7ad8a229f1f17dc2d04f8d91c206bc0d9806d08860fe470b8f8b9f0a1b7c5c54f858c5e189c34f4f7f9efe13cc27889d713460f847c2862f1f1313640b984d29f0f0e542d688329f0b13cc27889a307c223dc7be8825104606dc0d781b31f0227d436f89f11f063bdc2df84430c253e0e25f83cf07960fe247bc53111ed3e0629a86d49eff26dc4e084f7132a0f847c085351efd3e067be84d30c5e1b547bfc6dd13853df60b8817f09ad1e663cc89e109ce26e23ccc4ef09d22df2255c6f70f3212aa7bdc06d00d212fa7bcc5ad05d13dde26589c49eeb0b6404749018026002c09583cf00dd1dee03b89008bb7176c04442e5856a1a3417244a98ef612a27b9c1310d3a0c0a1c6c3cd07193dc671981e09edf04c434e83d309853db605d808e86ef0ddc1e0838a87ef0fdc22640e5822603923f2c10d0fca03d27b5c21d00dd3da6087821101e60b9c3b3871e812b028404a40e5818603927b3c079016a023a7b2c3f7011d3d8e10d8e589ec3033c7214e5f807e397a7afc00b002601ba151c009002201ba068c0d101d10a6e151829b0c7d10ce1d7840508653d760318067098d3d6e30182629eb30f3c05f844c9e7b18ac3db859e809f00fc1ba804e9cef0a6c0f0479b843a170a03fc1131ced01f603e807f0bc112b6256879b05d1102620480948b1f0f342c74b1184a2024a480c40701291bf60148f3c849f1bf4127890109e613dc58846fd8dfa093a266c4cd1eb23d6c28084fd13313d6e7ac89b70a062c427acc4ef09ce13ac4ca4f578a66134a7aac47501e90b8e10282e29ea7019c032838d0046078273ac01d0139390e09580e89c5f019c72148c98216030c0a88e2e834b02bc46440e582ba069473a80e48fb701dc04942a5854a3c320a4c7db19ee05246804f518bb215e42bf8f49011e01940f0823c9e9f11d46254f4d8f561eda7a5c0810f853d262ec82409e8f0bb47914f45983a045c6384f438216030c07942e385720b8a1dec3bd19ba0ed46744f418526379a79fc11b022630ba79ec6f70e22039279dc075010d3ce609584c69e6f0f2c1c64f35823e03340744f3380d2076c07743bd877a0ee466a499f933e16b44ce4f318022014c0474f2f80f20272244c3c509113cb609883c5098d3cae635814518a13ca63d4876f06212c5e09380ee962b2c6458b85ad16291e5e07a879709513c9e06780ec81cf039c02a8f069e4b1c0c04945db8bb60692791c5790afe3152790ce3d0ea13c7e20d83a28b07160c6354f1d821a03d278dc03f0076310278ac9bd0b5a26ea20cc62d0c7215ec2be8495092610641d1442787a6170a04cc099084d339e6738f149e3315e42bf821b03c13c5e635846918e1200e2bc857d0719016e02d8065017a200a78acc6f0ab631c2244c57b0afa12241d246f984961be2673c55d0abe339a3fdc7fb0ffa01ba789c21d0c1d3c4615e8c349e0f00c47834f0f8c5a18ec2bd857f05aa0b5c1af81f69e1b04a40774f0b9c520c32784c15d02c22f825fdc14b17f5232637a88c899d702f422648438c5a18941e8884299c304fc09d87c298ab08640f047f78d92228c3fb4c4798c2315c1488c1c84e733846758475188d037e06f8273052d2fee62a815d02c230cc5fd8f07819e01ec3e14f058c4a1b0a571c5150a162b8a781cae10a1e2ba2780c3c509851dee3bd87989dff08540fc4de184a2378218bc28704660c5a5ffc5a917fe1682770c6771dc13bf605f836e9df7010c020819e9deb0504747ce8f04693b8e1f084d6846b050411a831e9d1f18f474742358bbe08cc11a85c69d3b11542674c5398a63a744aa8ee312963b4477a8ef312a53bd662987fb0ffa3bd425c84bb1dfa184c2e0869d00de06ec77d4efd98a63bd425c87fd0ff6112c2b385c91df7) (ReplayFast.packedGroup 6 0xfd416e8cb3146d401e12c8fe09d67191c75950018d662d6c51c822320010fd62fe8cc5044a0fd472a825c9fc31b6c55b4bab97562ba27ecc6db15ed2eae2738af48ccb114c75e8bc50cca1e3c75e8bc50cd2363c4678b9b0a0a127c23f83950a762d625a8c5fb0c21187e75e86690c8e2eac6c788cf0aee2e442828451093e187c3ca853b08fe0e545a84f6d87c223da759c451093e332c5784b278c8e2c9a3a0c74104a91b5e10b81fa8c0b181429d86d69d3f01ec7b6429984e20a6270ecfdb185b1fb4366425984b20cdc36382588dd30d3c37447218136182474f85df04c1162e2f2858b11ce07342d58f7f0c1d107e13c82eb05a509661a782351fc22434485825915ea3acc0a08e1c84b308d47f08fdd1796198c35786470d1a278412c84bd1736114424f900714da09c4191841f146e0cfc1118e4a883f278453680e117361144357872116b21f3c7ec847f0f1e18ac2bb8c2d178a3c9c20f500785d640160f68370a00716bc30750018bea0f5c3774fe18db608d47f08fef8a02278a796c2eb06660daa725cccb1c951c86304809b199110462ea8240850b10b420842838c7a1c841f284da84b31ae473e85311f8204147f780471e5a0f14168863b05060a14263806900ba1ebc0d78199027e1c841ce83e504b207da7ffc2eb06d93ff62498f2d09313f063448457020a14c4249472185063f0228dc7210a353fee1f1853309ad3fe6298889c9fef11947facb2d1fe713fc4f04ff1826638b27f7c4570a621a2408286e91cfa3cb42494fed83ce167a7edc6b31c523f6a116c857045a13627f5c6870f713fa610981f69fcf1ae42fe8e5c9fcb06740cc8081013933162fe8cc4846b1e6411a8f6487970f2c2634fe3878e12427f0c68306c23e02423c135108d3f7e3ea8a369fbb1a0c1b0885c9f6714d41ae81411f653f6e30d862a845b117422f822d0bc13f661c883951baa2f12378c6f101e93f5e0b28d0c97ff0e745ff4597806a00cc2cb4fd5872a11fa1bbc45106ed3f4e0e0823e894f13f428089a4894b129425381ac9fa313f42738b288c7f175c31f4e9184fa3a427b9ce170c7d107e7b9841f1f4d186e2e5861b06151a9631386a49f9f139c28089d89f9b189c26c4fcb81c221b2759c1411d653f2633c85a09f8f0f5c3d445a9808a011c2d44fbb8bbe08fa39dc1e90e761c722edc1c103ed01d603a80a9028e176a145c5771f7508c60108023051508b6118822d00493f1622b863e9f8714a408281989f830a1401246658c8e19927dfc07b02853ef62918fa69dc7148c7718fa71c7d308e61186fa9f7719c4578459d84a61d042ce46658aee19943584fa584fa3e927dcc3cb07153e961138fa4993f00cc017824486ef199c64f424386ee16520ebc1d7048538ee0948e3a84f708a413d833106393ede0f38a709f6b0f6c267456b898615aa7d9c31f0baa177c36c862f09b53ec603e808e9b4f3ec40ae8fb102a2369a373c6e702ba05846814fb19ac6052c6bb439d808e0e740124f01842a07da601c4c31e02300a7d7c5d309b53eb6021804103391ac635884530c553a3e0a085231d1d3abe33a8577072a3a9c30f82c30f2a121274fc6091d3d30e6117835b063d23a63108eae8b47089c61c441f8b4637541e388e9083e13627d5c5ab0c253ea62f1864b0b0d3a4631e827f1d22136a26ac4d509ae117c1f380249f4f11741f284d29f4b075c0e54fa390ba3e8631086c49e531acc7944f938b5a01427b9cdd50b460f1c1d04ed788ae3b5a74cc2291d31245622489149e7b06dc781c35306dd3a9e2bb8f3c895b047425644a98b7e3a9a00bc035002d0ede1db84a8809f0eb40274e83822a3a0a1bec04706f91f9606387e481cb151c0724ae395c63c0a07dc05d01f51d7e339875e9eb304447c94121808604823bdc0a70ef5102605384089eab04447aa440789f6101a7a0c2011e813b162948ec48b1b086c2c64e77843239da7abc21d1ee53cbe2b38f589e4b0f8c7ab4de78402379a075c12901d5395e1768e568fcf17b43f34dc9814e37223bac0b30ee91f4e08587d28fa319ac3e847c98cfa1f223e3c6b30f8d1ed601887b48e8f02941348f250e8d24fe629893e9d63084c7584c49816a3cba608c66118910f061e08c1086f70f0c1bd48a58782229270bc27f1c2d3e7e33b88ba8f971a043e54f9d86ae217271cce390d9920de2dc8659106d3e6e7688b7c9f330f4c2634f978c561d6416242a582520a927cac3cf09850a9615280d09f2711d406380f69f2301b403581f5003e041a7c6c6590b25005e222844b002e0e2a7c5c5d50bbe10aa7c2cbaf0db62eb27c1c69d06e53dfe2ea823c9efb1d2c3954f658f32273c4db84f313ad3d6e33d84989d4302e404e4e73817a3d9270bc27d0049383e05c844c91973c8414b41218242232a6cbc27505923b6c18544a989520e1a6c7c68110b9355e32b86c2984f189c31786a2890f124433d8487091d266e1e183a284c7019c739425b84c6175412d491d9c52317a1a2c5b30d4d0a0614083451885205e1758e1881a7049c0748e3b01a613620f6c1b703da1e663cc84dd09c613844e041ed836e24740f686b5939e2db411ac501175907b60db81af03da11941f08f7d1f1218bc11a86b50a023e040db881b102e266a35ac3e11f1218bc7be81b70d6a3e045bf46b5836e1ad436d8b7a8d6b)))) (q (q (ReplayFast.packedGroup 6 0xb1c1628593021606f410080f516d61c7c39a81d30aea17943d4822314460d4c30f4e1d8fda04d47854c2d836e1d5e2918fe0861b0c3436f8242861b0cdc18686470db60cf433482750eae0c844eb87b997be114c4d88fdb0be2145c616475786660cdc18683210db60cf433482751c3a317c74081350442088c5348a3105c2219c2fe83530ea209743ab87b89c3b1db43a9886709d229a25d5c5f10a2e1b32537c35310b22eac0cc48cb836e15ba186c6db066e0c322c9c5f10a321b32186c333061a0c843468523036e2f7c2c9886986a61f8c1b845938c8e0cf43348275119629bc2c98e1d10d2298a70ec33d0cd2219c3a887e91c7a1b343ea8519145529be4e589b110d3114428c8e1c90cf191c13a900c861b0ccc28e8321067a19a43468275056a06dc5ef886910b20b74801861f1fca0c34078896d12a60b1c76d87d48c3f21640db9006861b1a3415a885920062f7c28e833d0c3e0c3418188671e26317c2e9900e90d30ccc0db8ed70a3a191c190833d0cd209d41b1835310d225b44a982e10faa40443b7876d1eda3ae43a9875b052a0b1480a81cd03c627b42db821e90d30cf427f830d9dae191c3348a57142e0b843ea830d0ed9219e32386690ede1db43d88eb9061a0b8434989fb00a2239c5388ff714dd0c363a98275061a3edc80485f710ce21a4308860f0b6e24522c9c64704ea296c50d82e10b253c8679087d4919717cc46543c186a6066200bc6db078206a400b81b70d1a0dcc29187e284bf089412f47e3918604c42b64017802e0f0415a81a90d1a1f8c0dc85a50606087480dc9071863174c30747e383520f0400b8c3106e50c3628e845704ea01ac25980ff0922124c34287e302663edc3b687c7061a405e19189fa9f6f09d43a9875b058a40247db89fa9863147415a868d18624046259856ca00f14742b68f571075400e03280630605005e1e080172005096661288c30ada189c31e8258a00706a434685a505f6148c0db88c29f2b184c7b78570918715b47ca856e802f0f040d48f3d03523b5c28e84570d1a169417d82f9036e327c7198449002e24546088043008e2134461891b09323d3434289249edb19a43238823104a268c4a989150c2615c42d5849b0eba1a5c4f687df0bee400c3d888e713cd38ce30986110ae217542fb84af1d52170a465c5f1143516960db837287830f042d0c6db15d90f060d483c10db629a4170833d04ea191c79e8a311eda275a2c9c0e111950f060d486db067a1abc2d089d71e7a2e5415a8a31200e15d42bb8bb1176e19842d78a3d0b2617dc7198eb10782169247dc5771c8a01422d0c1b711fa23ec2948f3d14620dcc80882fb0b41404647e88fb0cd2191c1b982dd05f60be448a85710c22126c2fb8697176e1f7c75c80508b430be42d589150c250e662da86850bee0e642d04fe1888a15ba7ecc19703320d4c6244e898a0213f44c14bc38a322b5212cc2fb02560ab208fc11f020d06a612c83370351096636381a983520d5c12182591fc1090e5e1824303520d5c7444f6d81c20c8c465c8cb0fa93a264f184e9175d2f0e5e18e8920212f0e8088ea5048606a419c8647202e0d5c1a98af714722f0c3598575200e2e747b68b2f0bca0e147a68fd9178e1eb42c290198b5621f280bc24303520d5c4f150118352090c1ab89e3200314045e54cbf8af632fa121ced104853e1636183e10c4e3acc0c584d89d673acc361424383520d2412143f58bee1a142d785a08487400412186db09ca2cb2121d0010d921abc0d4833904b21a347c286db15ea2cb413a8353146e088c2f983f511ee40441ea85d30f8e1dbc3b68eb90eb640545e28243178215d42f287a8a0031e640d483490d921abc8008f850db62bd451b8f6d07eb27840d4833917360fd4803500d85c240260708323052d401e11182750cd2191c2288af10eda1f1c0ab830aa0030d4c0d44f4d9f263d3459343f58aea2f042bb8ff71789090e34283f50b5e090a7fbc5f720053fc648886db12193a662ba874e8f73078c16241a983521ee4621863110b91ee60d487b9065e3a623dcc7991f0a391c0d4424384861ee27f7c035005e0ffa121ceb104853f6671e8a3920023fc43e34cbf88ae32fa759c62709a506a6346825903523abe671833706de0dac725c12d18630c0c5d9c2191efe3c4a3acc1e70eda1d6c16246658b5620ea30fc0ff035e3f9211ac065012e2eca0d4c259046a1d6461881a9156a09642738aaa835308d43ac8275035230c4359861f09ce19920d4c2591fc230c419e8bcb09ce2eba0d3c1a7009206a2618c5e11861332e2f68eae986309647f0833d17960cf47f74bab9cf609723acc48f0bc22eaa247cfd915e90fd6342853108ae126424785a101fe3e6211ac23507ea178629a88ce87eb403411a82591fee0fd48038ab487eb1a3425e86b30d720964323866904ea405c5e58b9b08a2127c7598ccb199a1fbc31590090eb21f3c1f185fb0bc20c8461883f48bc3333413a86b31c9608842f04fe19fc22ad27fbc2351eda3fda80ac669202930c62fb890b121a0c84308860f06de0dac05f85b50b6e30c280bc6db1fdd40560f380510d260b12809c7c7120a0142808c1331ff1403e099873ea01b2bd4280898aa017096c10b8bb2a013127c12c8ab50cd21b3470685f10a662d62659c3d108990fd65e28ab506d6) (q (ReplayFast.packedGroup 6 0x2ae41218af895772aec1218afa95b70f141d24acb89521a82530c3d11ed5263612c8aeb182e2b6a12cc25915e62bfc5308acb131a13fc56d4afd87c63aca12ccaff16522bac361865715fa1b7c19b825916012ca626e8ada95ff2bfc6678af316522bfc6678af30dc22bf4719c357118d0d861b08e52999f2b6c66784e715d5333e56d8523036e3f8427e8aca997f03f417882d49847148c6124c1789d22632594c6dd1601007e00d801f028529ae38d87391ce1299e0398092927734840b38d7887bb0f7421c83f88dfb030c37e48e78d72397245dc6b91cb503ee02a80fa8b2719b42c948678d7232fa3bec651199d129e32888e6838b071473b444d85f238ca121c44d0efa090c00b84a68fc70ccc53947e1945628fc1ca8a1a8efb1dac226c5e10899096629a82588ed7005c76889f5048613fc59d47598ed6360c0b38d288ea309d43ac88b6889b1df42268ec70ea11df63ab875084b30d5c12c475786ae3db442e47558a5a22ea3a8c751002e276412184ff16511d46121801709ca13a44d241db86e6184417c81da8bc30d5c2f044a390fa2f62226c243049d10061e7844c84b33e8436a424384b23c4c12c83570946100412188cf0a6a3c2c12c83570d1a0ad475744a3982e1006763825887bf14b446742598eae09621c6c44507fa10043be83df071a3b9212cc25905c2191c00b86690fc6090c2518ed113ea0c8c43387510eaa38f43f088b70d2e199452247e3927609641708647002e19a434682750d6606dc76889f5177e03844338ed70a461d4446187e3174e15b40958451184529862918a58927713a400b878f9da227d212cc2591e261e3a12cc78f04b2005c280896e8f1f0964323866904ea1acc49d8a6b1e42090c25183570f9617843c74a5987c23aca3c7cebd14ce29842bb8451119e18ac282853b0f1e3f5452c4f218a5a0d5c36a86210c5e1b0c6128a6894d724ec12c80170d1a0ad453c8a6b1f0a3aba49dc93b182f1374121493b9e42114c12c852d182e0d54274893a9edb1884361493b8c8e19a413a86b312d224ec2bb81e711f60cec3498f969e43096400b84e912dd096612c86e103523b1c3ab4f138dc23aa676381a88eaf1b840d48017036e1d5c7e745cb8f3e1e945788ebb0b960c4212cc25904863aa41ab8ce309ba233c29a8f0b89ea275a754c2590486005c67184f513e9096676382589ce70d5c467425999c6005c34689f5036e13a45df8ed70a460ccc12c4e3384360aa2711ce2309fe13f44b64e2392b6140452b4c5f98be140427e899698bf272c27f8b20982314846124a6f972a13a44e54a3d8bf218424fec3571d7908ae1998c1103be3aa47bf8245045639cc30845af8b5e16524cec063089923ae19d89fc8e83079c3a08f92916f09d447547b98a4e22da3cbc2230615191611381f48b1f179c2f1899c8b0f04443cb42c9807a00ec16442c78bce3f1a162c5750bca074e35985f304461ea206fc2b31fee395200bca6f0db61b7c00b824316f9005e53786db03a6005c06f84451d56254c23b86db14de0cf43348275058a1fc43f78eb90eb6405414a89ec81bf1b6c53781d3002e275c4d184e51381005e0e98a6f0db61b7c06f83050992005c4e041db85f624520e9cbdf03a63c2c09a8a6f0db63c4c2228eab03b61f1c2748a2283b73c2c53786db067a19a475d87f509d228f20e9c1d3064629bc36d86df01be0cf418284c9002e297c5ef8b430be2076c3f887ed0f620b1c1f084451f7a0fe430886130b1e3dfa163c6b31636232c1eb81cd03be2e0c2ba86450bca161c71185ab044620ec51141db97be2d0c2f888df11c219a434685930d9a2dac28281b706e60bec17c89151c65074e0e98a6f0db61b7c06f833d0cd209d418289c10c8e1ee400b41d39e42111475580df0db629bc0ed82c71d761fd419e86691e1613a40e942c7867a317c740813504460b1a790c1db1e2729bc2664f0b94de1b6c36f80df060a005c5b94a3d97562d0a0edc6df14de037c18284c9002e1b6c19e827503b611147558a2304463a043b7876d1d721d6c80a8b87052b17dc30841db8db629bc36f80df060a132400b88df11c20a5434688cb03b6148c0db837305f624547198f94852b29bc36d8f0b13823c2c53786db01be0cf43348a5f052a28f475d87f51e26111475581d396e6288c5d588ef168614140e94f1394de0a542664a3d867a317c3ea8135058f3cf451842958db629bc7858a5f052a3b5c2228eab0c920b8453786db067a19a413a8b6b144617cc3ea876d1d761d6c3d387f5058e164c366847316861a5c2d58a3c852b19241708a6f0db6037c19e82751196073479e82951e42288a785ca6f0db61b7c06f833d0cd209d41828647002e13242298fdb0fda13a45ef82c49db714ac21f856e919709147bf88ca9c3b089411e4a6f81be1b1a465c23d1c4e184206fc6df01bd182604d83530c12332239ac35310b1187e11285fd04b90c362228eaa858b26c45d589d6852f0d4c12e40df8666037a0e9c43f1195037e19b830d06420cf433482750db62df44e08bdf1686037c5b98e1d1755037e1868337064206dc52f833d0d1a148c06f8c5f1d021f540998221144617f453740df866e0c345ef8b43064219a413a89c1036e148c7f08b1b07ae17c452f864905c20cf435982b50ede1db475d87530eb61fd414b829501be) (ReplayFast.packedGroup 6 0x1d060e983d50c4e14146128347053e197c00b888112fe13fc548465b97862b92240c4811319168614f83470dbe2f7c0d4458b95da005c55743d5853e1b6c14f834703a6162c28581a90a2e0f5400b865f0b42279454c8889110e06dc2fd81da8b430a7c1a381d30b16142c0d4865f17be28d22c5c29f07aa005c1a381d30cbe18a4557891905d60d3c5ca850f12350f560e9829f0cbe2bac72981b70b42145c36d8edb15a90d1e14f86df053e1b6c1a3829f0cbe18a41ea8aa1002e2b742c58abb16e5162e32f829f1542005c56e832b14460d042f988e111be074c282852d0c52188428b851516862dac1a48b2918360c5c09c813d044217545ff8025170e0e6c3a080911f150f5632f81d30c520f545b9851512322daa1eac65f03a618a4313891916d614647928b42868f0a7c32f865b16fa0d1c56e801715420d3457c429595b2005c54f41d3853e1b6c1ea849b052a197c0e9829f0dbe2df40db84450ae50f5614a865f0b162dcc1ea8b4303a60a7c33186290c421b7c5be830d14462bac56e8017067e2a845d58919069e205c3f78b6b01e21e44756458b852a074c14f865f0c4e308c71e43d588ee074a14ac1d30cbe0f5414a858b08ee2d523ebcad5002e2a622c5c62703a6308c71c429587aa0a7c14a8af28903005c55e429583a60a7c32f86290c4e308c14a8b9512322abc240801706922bb214ac62703a6308c32f84450be20a7c296849f08a23e1c14a8bb687ab074c1ea865f09d211dc4d843d58992074c14f865f07aa07b426e81a9088a15bc2948a6e890306dc667885887ab14b414f849f08a617c47c3865f03da13a426e81a9104620944f6839f8bee076a15bc4f109ea268a0e9c29f0db63a3c72e8e5310ba0a7c32f862903a6280c00b8a0f15762e120e9ce8f1cba394c14f86630a5a15d432f86270be60adc00b833f15221b342f284e50fe22abc0e9852307aa134a15bce5d073e114414f849f0be63a3c33186af0a5a15d432f86410c5218842c583410d9a1fc43f78b270f221e9c57884810fae0adc1c886970b56396c7c7898c9cb7197c3148e5a8b172a145488abb09ca2aba1cfce8f1cba394c0db829f0a5a197c1cf858b06720d047388a848b17197c296829f1cba3a3c1cf858a964f3ae43d88f93164e2a422c5ce531cba06dc32f858b1cee2b3a2c5c29f0cc617cc366858b0fe10e7e2f986630aea005c19f8a9115521b342f287f10f62074c59384a707ae2af42d5839f15313a3e4408e529cbb394c440829f0cbe18a472e4e77869239c6195836e9cbb1b6c550801715ba396e55d84cc9ca738e414f865f0cb638f636f8b7c9537005c54d4e3995e60a7a5f5c34f1ffd2e1650b84e514612dee2f885f3140d277e199823c8cb71b6c14fc29f13be1b7460b865b13be0a7c500c4f317192796314891893bf198432d829f0d632dec28089de8cc30ccc0db829a8c4708a4120429b8cc2196c31386250c46188464f837305360be417d86b11efe2454224860f0b52170a30cca01067a28322c5c7b10a5a1904199858a848b0ccc1224359970a26fc2818b1883b70ccc0ed429f8cb6197c310829f17b60d644f28bba86b3196c32f8621053e2f6c3aa8bc9066313745c5429f8cb6197c14f8a4106620d0419f8e3d157d0cc632f865b17d62eec30c8b03053e29042f98b8b0c4a0cc45af85fb1cca394a198c4530a2e0f6c114827b06620d640998e39157d2fae32d865f0c322c0c0a0827a8f53170c30946b19efe184230cc65f0cb60a7c5208b8b0c52189c3108619157e0bac48c834f1c322e8c07886b10a2a14647388bba8d6319b42f986cd0fde1e4442c84c11791186632f865b1716189c30c8b5f0d62114c7928bba8d6309d4337865f0cb60a7c52086af0a5a15d4320862715e21db43e381331c4a2eec09a89f08c3309d433786af0cbe196c5c5852d0aea190430c8ba308a22fac2c946198cde197c32d829f148217cc5c5852d0c8218643668bab0a222eec5e48ed7166e13fc4f8461984ea19bc2ba87f10fda38a435887c7177604cc39f83d507c20b1459b429f8cbe196c14f8b8b0c322eec3128fe68c3313741868bc886171abc2f883d70f521dbc3f8861906150a7e32d865f166e2e2c72e829f1e7a396a72ec65b0cbe2cdc1a98e5d171539c67928b5e9cbb216472dc4f11791394e2728b369c73133c3378e389c7b0a045814b238d5e09d45918e8095770cac55d4ccf853e0dba5c2c4fd0a0226825c0c32713e52bae1a48c3c93cb0d5c7c0485d836e0d4c5758f028a5b14b4330885d0cb627942808b8090bb2174330852d182e1b6c5c24c178c423e725e9c5fd11752ec61a7881691030bac0db888095770d2476f485d90ba0d2461e885c923721640d4485d90ba06a4330852d17622f4c36d891b15752f4e5d8852d0cc21b6c1a78aba976321747544b2986560c62580c5f91d812bfe30883d10b85274627389d095f33cf4575c29f10b12176370852d8cc2196c32f862117062f442968bd310ba0d2c1a88aea8a5b198432d865f17a22e0c2968af38dbe06a248cc2eb0dd114b632f86610cb62f445c1852d12322be43b58ab915e6246e17588589233197c33089e7123624645c183491d1e13a45d8452d8cbe19843108aff15f20d7429686d495ff197c3308b830cb62f441218ab90a5a0d82579c349069e2be43b58ab895d7))) (q (q (ReplayFast.packedGroup 6 0x15ec2bf8897048e07f471e8c89048e225c2bd857f03fa016c71e8c8318fe16941b28c59034a2c14170833314a506962bd857f112e091c0fe805b1c7a320c08c820d131a15e457d862d0c4a1a842d580510f6e1eac0d28f05160d069645988af0c96178c2c28559034a0e0c56f45a5916a016c31686250d8a16941b98b0715ee06bc0d986e115962c12427c63b18851f8e73b82750af615fc44b824703fa016c2bc87e306421e5c3b787b11d720144493892b179e3c145ec864b0bc63ea44278585190632241b28c59023215645c4820b0706069463f484f8af624a4496857f0afa213c71f8856909f225c2bd8bb909ce213a3f1c62d0c4a016c3f186a10d460f4c2bd857f112e091c0fe86c50b4a0dcc1b5812f02f606cc0bf88d103ce2f645e384fb13dd23462e785d71d96301464b80331652086c647842b00de103446847e38af6225c3f1824719ce090c42747e39cee15ec2bf8897048e07f402d8c9b19062e0434a82e119260f4c48d821b0af639dc13a8ecb06421e5c3b78eb900a21f8a5c0c57b1cee18945eb80510f6e38a445b83210d8a2e045ed4e3d931a079c508439f873e2e3a673cbd71582079c521405b80b62ac2666cc6d18b2166463b43bf87720efc66b4c678af615fc77f4c399872270c4fa84f313c530e661c900116fd30e627d8c1f89ea2e3a607c3a319a511a65f78bf508d22f8209ec13d187123c678b8c1c8b07160c63b413d827204f43e148eb9ce232ba428c8eb14a5213e5c481e71545016e76f85bf00b61a742bd88970afe08740fc85cf0c222f7c2608c0f109e225c2bd8043111a24b4428841903ce23c46498c3708ea323a427cedf05fa303c2df805b0b9e1844225857b112e15fc10e81f91cda17244458929109e238c0f38e3d183d303e02d85cf1dbe1844225857b112e15fc10e81f90bb21894420825d06020d8c789405b9e42173c02d85d90af6225c2bf821d03f2097202dcedf0d3a15ec44b857f043a07e43128f2105fa0c047a68ce707a23b9402d8f4b199a32842ae824b18ce3d8c607405b909e016a7a5c3010d3a189412882491e9630247b1c369017e0104789c6c509513b962bd8edf05fa3c6434e88970afe08740fc85d91dca3c4a7a6c8970c7615ec5e38a39156e079c644833b18862bda7a5cc5d0aba32ba790cedf0bb20bf41b18f1904793c4e649855d18b1339e76f82fd1e321a742ec8ce71dcb0da411e405b90a2016c77b4edf843a3b7a44bcab11dca2ac4316863b112e0d3c1b882d31cb61f0244bcab10c5a18ec10b88969e1f087471c4f0b8b9e18321f8cbef07e23352772c21d05e63b7e71c8ea89d97176411e4ec180ce110c0474eaf842e07da756c3d3123531ee105820d18f53aa62e786109d1f18b431286a29d0f0ccc1b9426b841a02bc135448b8af615f424583a49cef16ac55845838b06315a738cc2108d232923e0c2170f8113062bd857d0981396e2e785d906be396c7874e5d81aa3d2a72dc17504c12f265e486b09ca706a45be42858bfa0a1271ecfcb104d243e49989370dc2243a71cc3d11235333e2ea860e997f131c7cc8c25879e184a611c6df03521b6c5be4bc983522dfa5e1c3cf1d95074e0e987991eca2ec627a8b7291ab06a4358489583522352218c4310bba1f9a33fc5bf0b8201ba261c8950cfe130c36186210c4e2c9a44ac8ad1012140444a4b8588ae309244dc05900aa12fa33fc67f113e015402c84bf112a14c426e889a8cff19fc44d851d0987015402c84c3112a355c4568501101119fe44a84e9101117fe2ff867f0b51108e1e283cf084513567d38e3f09a92d1e2d98fc8850b234c308809105091e5622a87bd0f2a154423f4b35826212fa594c0331ec52c9e021804709310a6e0a08fb30c6218f414d45df8bbe3fba129c5ef04a52be6317863d069e32fa36ac1e70446102a293c5270da92bce36e86b0923311547da46b18d62246256ac3c307492aee0ba83708ee319c43b84a8581e21ae42eb83e71ee518fe35c863f09b5279633586cc8ea319cc3a849a39c56164a302c3570c09246e2bd85790b8524667688bc890bb0bac1998817869e0daa129c33b116e079c5a38252850f08741814233850e08cc18f47938c521b123b8c5ed1d0d1dae03d80248e831ae47e246178c3a185c19f877106251b960cc80810339198645186e48cbf09e448c465b8bda3e1a296caa904862b9214fc5f90c190a6e7d786d883a713ec7b240f1982e074c078829f0cbe2e3c3708b7f036e074c078829f0cbe2e3c3708b7f06660a6a260c3c70745128e2f7859a868f11141f083f881e30a7c33081a90dc20a7c33081a903a6197c07884dd177d03c60e9865f068e03c456143478cbe074c14f8629094503c614f865f03a619840d48627068e27945d38667126e18845d8834f05d6107c0788f2516c6143426087931d721f9c5ec85f703e20dc430786110b6a0482251c24315762c1a1a3c3470a5a0a7c2d681d30946406459a84fd1711128e1a3852d053e16b42d581d30cb62e242fb8ee50945196e1a3829f0b561b8477381a88b430d2418b44a38dc22dfa1eac50d13650e7e583876b15850d1e0e9865f053e14b42d585ad094509662e9860c83a7168414f83470dbe06a40db83d50c4e074c2828c250db618a455d852d0cbe21743a0865b115a2b3c4558a0f12322a147a6839f04b1) (ReplayFast.packedGroup 6 0x32345f780ab007a3cec37f86f51cbe02146698f1f08b5009e0398cb7004e0a341488c7d1e322ac2013c0f918d6068c5f7826500e632dc08a862d0c76099c609817102da0b546638929004d099e07c816f18d5068e03980dd0c7618940d182af04760ab2132c0a102de304a0d1c0f918d6257c782846712da335c279856712c903e607c80af194903e60398cb7022a03e40d141d1841a329207cc073196e045401485790af61c9c394872b0e1a1d8c3a580f918fa329410681d1051a038c17480010d1a1a4c37a8cdd075639aa0e8c073196e32941068115005215e42bd857f0afa3c6415981e119ba32340368e5f04ce334c12583a30836304a07cc7270e5e1c3408a820b012b0a44071800703a101ce04a88f51d52329407c8c6b02ba02bc039862515621b0c2e785d90af6087471c83d104ca0bcc2e485a51082207c4028c8d03ce1ff2134c56109a501ce05e80b917de304c039808681f303e431685cf06ce08066638173144907fe25284aa81f3025447a8c5101f22fbc0a68ca5024302ac79d40f998a2031407c80950e1a04846358f2b0226038c1468f2318fa07fc1348209194907fe754857b0afa0eac02682010726337404283b303fe334c38e83a30e0e100c20d8e131825080605e802f19ae0efc16683b119ba048c669821d1cb103e601e80f918ce3232090c1210402031404a870d029e038c14682931e4631f2090c12d1d5202f401780950e5e045c0858cd7187e0f3c7318121191a086463e83691e823302134cca5005231ac08980af1e563202100c3691981025638c80950402319a04ac7190052323401e8095187e042c20481ff0de609a43848cd484d3025461f80c304d21c641e783c319ae3d546694269991a025461f810b081200a401e871903fe1bcc316863b0c6615ec312842119ae10641be8cd304d23942210cc8d012a30fc0858409005200f438c81ff0de604c4210846f040e33642b084be8843030c08580f704d30b0c6638269194907fe61f857b0afa0eac0ff82cd072633741d98cd3074a11bc3e94393843a1a7471c42cd875618b431d86330af6189466b83b108321d320ffc5790af60b3466a4095994a07fc663809504d302bc1c94095991a080c04a874904d10e4e1b38c6a812b07fc6638c8d194a092c04a42cd87760ef466b869d0f3507fe0ff8339059a24a4609839300b61b2c0c78cd8872718b42e786d2859b323465282030b9e0ce43a4862d0da6016c3658cd9031e304c052826883ff323431685cf03fe0b346638a250726044c0bc8c6a87270b3466382b50e6e00a4204839319ba02140f5871b037a31f40198f23053a30f46608421182602946524421808615ec2be8e5d18a20c1c4c6859919a6108424683a887270e4c1668cc70246010c15a803d0e6e1c3c63e81bd0e373a540c78c128e1f08740198f4700de38e41d58cd50de61c260598ca487270e4c204c20319490e4e04f8067059a331c15a803d0e6e15e42bd86f3010a33743cd8f470d3a31f466b81bd07763a5466a80b9182507fe15a871903fd081e237857b0afa11cc23e8cd715b6334a100c2cf056a07fe7a18c3e83d700f410386f281f300f401d8c8d059e30fa013cc13004e299c38780e2812b0634609408587560efc1d980838916334a013cc130142021401c857b0afe001c10080830306062c0b88c3f19b231ac061810d185202543828739004e32340fe824703fd0256039857b0afa102404a8cd5080610344cd8cd2804f009c39880f90e1232da07cc71b0c5a18ec319857b0c4a081415e81eb0dea03e41d5846f07261d361be8cd28107030462880c5018e30a461f80310086020a384c7b5111e31f41468de683d3081415e81e883ff304c0508a670e121d342bd857f03f207fc1338ca48403173c2ec82611826331c4948073014224ac3828739000e15ec2bf81fd191a2a4c61f80c701860b0c6288c2903d208141008cb70f6a31f2549c0c1010a010c5498c51010603140188c289527331c31685cf030a289666c892d8db21b2c02d49298af615fc1238251125124ae2bd857f01262c44123892983fa3232493c0a3015e30223e0c5cf124e1f043074927912e20ec75588d1842e38e244bc62d0c4a169435088af042e0d3472d83708b4b0bcc63342658af215ec030800f0b85069661d80cd1841016e2d281a50672016c44b863b0af615fc621826503fa249c5088e3d19060aec4688c36924f069419c85a504ca016c19d8f05148a25541b881b709f628e2468cc7f034a0ce402d824d157630122d2c1a50672016c2e783710b4a184402d862d0c4a1a8c09786a1112e222c44680bf0cfd16960d28339112e016c1b88ac11e0a2b0c37081b7156d09960d28339112e173c2ec825d115e183a0d2cf05034a099402d862d0c4a1a8c3508897111622342e78ac30c2217043f58ab709e62a8a132c897034a2b042e786111e0a2b0c3708ab7088a2a4c27e8aa2827b04f4022826486b7169463042658b9e17641ad826502791d1e03b8746827b18ec09e41a5834a225c1a9866511a10206018857f0afa0204067802491a3173c2ec825d115e33420d2cf05034a29144aa8501144922ce33f8ab0915f15ec2bf821703f1213e3f18a7914a60c9c4b747e38fc60ca41918b068fc727d41928992852f173c2ec82968b4b3c4462c41a5834a0d2442741a58fc6)) (q (ReplayFast.packedGroup 6 0x1e620d2c547034e1c9438b8f1d08de11f40038ca880ff010401780790f86069461d8027189e05141a1837d00fe1c3439381a686fb010401780790f8606942358000868730ec0c7854d19610cc61d986f68597173c2ec857b0afe08540fb81f91cc60b2c60a42e593da26f427389d285c726ec4e889e6859b26d44de8395134d0ae60ae8c2e852702bc0548be8851f046465e427396f216b45bb42578c5a18ec2bd857f03ee07e412b82d484cf33b47a78ce484cb29bc28084e71389081e10e8e6c83ff208400b880483a3173c088c3930c1d03e620185110fed039e5f8840d17ed034e0bf86d28113042c37e40878d82318a041c4e30105021615d8f6881031b8c3fb407584e601c6038847108e63102038ccdf08fa3112013c04301aa021a000c001004e0f244014031983a059c5f340278002200c1e68f0a8003009c0188c5100023d8461440318062304c01380850a7e01c42b18561091231ac66a8cd3029602043bd40718062304c01380850a7e15ec2be8cd900e231ac0a58075079e0224201840d181d02260518e1301031c0c073407580e215bc0424071804e02142b380d28063009c042853f000230a4020808118a204440188c3f00e233642b18c6b021a02245f783f100e9022608885d707f23d9a038c0710bae04441fc8041000230a40408c5102aa03e2038c041000230a40408c510996175c08883f90c7213647b383f1133100c60888cd500820004614808118a2009c042853f006203340c787c319b201c403c8bef07e2055405680890e021e242198cd3078a122a088c027010a18b42e785610da2336402d86cb198e04440c68c3e82230214013856718d601040008c29010231442b08cd9029614fc06382071e3a1c5c073c725034d009e0008c2901ce033c62880270296055c6358cc106662c5a013ccd70c7200046148f35187e099401385d701ce033c26c8c5100320214316811118d6159466c84931eed009e2378475004d0446042853f0fca027c0548bef088a023a073c639000230a479a8265059a30fc66b80850a7e175c73f80e901da31ac0358419000e334c23a80e718a21364063814b138a161c2738ce314dd039e66b800118523cd461f826501d201ac20c800719a611d40948cb703a239fc63582cd022200ec042853f00e6039c60989b51022028c0ff426581a615cc04240d38bae0fe40008c290c4a034c100c6c3099907ae31686390086011c24a41d58082329a0d1c3cf097d02160d18c6b0ab2000461480850c72175c26c81d5006215fc2be881b1c7d068e00081a31851075604285d70c7213640738f8918d5039e0008c2902c605846608bef0666039a0d1c0850bae034a090c3cf1e7103de36f81a91371037636f86db13c103162bc857b133d021604286250d861e6204ac6b109c20cc2042cf050d6a3c140e940839722271427d8b9480e70104040402799a6001e2bd857d15a900060038001004e05746354027836e0254663808317de02146528073196e0454316863b018a0ad416982d51cc2009c0ba876118a2304c38180a5049a1f6a062c09501062fbc017807301ba173c31c85d90c7615ec2bf857d018a011401381fd04c201e40ba8dfe818b32940398cb7012a331c0418bef010a045406e863b0c4a323414b824905720b8c4ff89f70ec20ab419a877314061b741a14095800e00040b88c51029e0d946604083800e00040ac816518d633041b2800700020534628815918d618b42e78200804f18b42e785d90c7615ec2bf817102de05b413082d503f9001e03981d1196d00060138cd500e632dc08a8001187e030c0418bef010a038c3848006810b01cc65b8291051e31f411d8cc08107000461f80c30076009c66a8073196e045401480ad000e038c146829118fa3c6465283bd1225001e061803b19aa01cc65b8115005215ec2be870b0e221c5c37b83ab077a0ebc66983a508de03dc15a82bd115e3232000c02719aa01cc65b81150052020c04287110346000460980390de61cbc003809518f9021e2bf857d005e1daa003c02719aa068c014808300e632dc08a8001182600e437988f5010a1c44021857f0afa00cc003828d01c6030400180c5004a314403d808717dd001e0398ca5007232dc08a80290af20acc37c8c8c8003009c66a81a3010a1c44041804300e632dc08a80290af232940008c7d0066397462880c501c60a3414782b31e3233046468cdd047607ac5f788f5024100060428711004e33540d1808300e632dc08a80290522038c0008007105d068e05380b1182605d46354085804e33543848029004e33540418073196e045404286f681f33d9c5f74085807a32340008073196e15e404282b318fa0a44400408581ba18ec2bd8625051a0abc74182b51ca9020e1d583bb075e020c66b4027804e31440628073196e0454042828d01c61c4c3b380dd0c76189415782ad03a215ec74182b51caa32341718cc701f20d946354085834631f40138c51018a01cc65b8115010a038c38987670e221ccc0e8857b03aa379c646896904ca337446882e5115d09960398cb7022a3de20d1c02718a203140398cb7022a021407187130ece074478c8cdd0d260ba2042c02718a201cc65b81d1022a0374014862d0c7218ec31985790af615fc2be862505220a3c63e8cc10066078478c8769056608ec652806d19ba) (ReplayFast.packedGroup 6 0x16ac47d402f81a221e42738874801b003406d802f0066209c11f81e901b624dc28185df118900362c0805f00c221dc4fe85c28017017c02e80db10da3f741be830310ca214c5cb800d03ea20ac005835b05ce21541a58ebd1b1e218c08381e70576165c42f42bb80be01842c085ad0b86367443082bb1be10df606d8e3310d90d6e31080db10da3f7476a885310aa0b9e121885a85c705640a28d1084a7088c12942cb83ce1dc20d1c6770ea9036e06d81e911be07a406d81a3118213fc41142978bf610fc28f8ed8834707a40178035001e30340d14293867e088c42341e9866e327a0eac5f7168d036e0f481d501b507a60f486db0d7a00d40ea81a3068e13f445f4257806600d42ca82450b5601444904245806600d42d741e98d7a1b6c273800f11f1075635e800e83a700bc0198244811303c417e86a0807700ec04441d18cf216cc34f41bd8b6620ea0d3c8d910fe090c45041a58cde2c8a0d1c1a30db61b7c48541a38d621b7449741938aea2caa0c4cd811a4e05346d8417b9a0235ec0a38d66824f04646c540f9910e090c45540d190fe034444340f39116238c49982431161039e34480f104f21d0206dc6db11b9034632e859681830114021863d0c5e0b6a056c0b90786106c73a83a2814f229c66481f4813f379407880d0813b005c4bf407f813a262c60b899300fe263c32b86dd132101fe04e898b182e01fa04ec621013a1d544c9409d813a263c32b8991130e027c2738988813f02744c789870cae2644053809f0c25029e04e898f0cae26444c38809100e1a6404f85231df1027e2228e88813b3b4436d8990810f0d44293407f8dbe264a003c00700f2012c61a407389a61332026c4450999001e003804b9e0a07b2024c1d30f321ad2004c3f9011d001e03c80a700f201fc62680c7000e0024024804d0096027c00086390c7601cc009801901b6023c1f48c5d014a30040798c6d06ea021c04e83d1015a081c630835b018239e412387610ef231241738387086e13cc0d440c180f20024003807f189a031c03986390c76036c04f8c5d014a30040438c57002602740568c59037a03cc636804918c20d6c0f48e790e7a1cb438f8de71eb20a346f28c70813b01e400083810b060272056c3d1042e39b412b40878476021a04ec6390bae13642bc809d0a0213bc5b7409d8d7a15e4171407380f201cc004407f801201e40398079015a000403c800900fe31bc0678c1d08d618e4060809f1c6a0fa400380490c5a175c079818918da31cc26984990e2a11f42778b6480ff01e403f400780f2029c004809d1e0a01e400083810c7615e431280e7019e30742358007170627040b48c630476160c1c982af188e297a073c07900e502760048079013a01ce03980ad9802029462e409d815a01e462680090c72176431d80db1e0a039c00389df1bc9001e0008c71013a118c0038b6b08ea31b2073c079013e3c14000823b1e66318c480815718e2118c4e040ad80f2029e637807f81663172039c02f0afe15f40ea4009814e02ac0738009034a02740038ca9187602ac657847500020dd40508c0900f2317431685cf0c7218ec31280ad00e6313c063817d02f601fc07c8cb0815b02ac0508c0900f231740008381184223ac4da814d02de313a04ec62d0c72064c24a4009814e02b400480ab1959002607380a70156028404f83cf024e04bc604804101e6068c0d388b303a2017c0048257052e02720d3c62d0c7239a40be84988347029c05580a1181203cc093812f079e039c3168639083a126425f4127814e02ac03c8c5c81cf029c055807901ce068c2b38c5c81cf18b42e7863901ce125424985250162130430640e7814e02ac07381a5088a32bc055807918ba00042b28075024d069605381a3815602b4656412787e6118c58740e7814e02b403c8007036e31ba053c0e717e201e45f38127091205f45ee80a717e6001c0c9c3c30831049e0d38bf700f22f9c31685cf02f624b45f640e797c618b431c8391024e2f8406181930a0a12640d1847d0a0a00041ba839100f22f9c31685cf0c7218ec312807f01ce2f740bd816f01f31b6431f80f900b5068e23e850517c2030c0008375072201e45f3838100fe10140738bf317ba159c0b7846911922f920c9c07917ce2fdc0d2817d17b9049e5f1807917ce049c0c9846f08fa11d45fb8bf50ac60a4c5ee80a703462fca0c9c00106ea2f8c0c98bf3014e2f740398be5018e0b2c5fb840500fd0b2e0538bdd052701e40be8be68327064c0d3cbdd034b02945f4419380f22f9c000837507222f8c31686390c7618940398be5018e01fc201817d17ee126431f80010702175c1ff8f2f09962fd42318b6480ff0124026807e81e7106c058c57b0afa266a03fc07f01e9021639d80f280ff1c743bb839680f302bc4938293016232b403f8041005e01e43e180c1009200040d3846b18423c1c62780850806107420d8cb11952151c265847d0a3603d2042c0af016232b400081a708c632bc1e7846b184204ac149892700820d0c04f807f005e01e43e180c10b9e176404e81a5196215840c984c71942097433f868d059632d40428c9c834f02bc149892700820d0c0588cad013e069a1a1c15d029630847838c4e834f01fc020802f00f21f0c06085d70c7206946588189083a02747b38f05034e13644db41a7861a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc05540a9815202ca11bc2371d6208fa08fc70f023e35fa387c15d029635aa0b1c15d02c6052c6b3470d821e000a385c1630e1505ae0ab816b1a1914ee29d816102ba33f215ec70d057a35c2171c70f05c6051c67e42bd82b2346a0afc5d707f104e618b813902bd05ee11384d0823f05446d740cd819a047a001c2bd0005054e0988302829305240bd81531fae357a387c2e31ac51c360a281471a111c2e0b0814b1a251c264b289e1064a262a383c9f1131e0c944b5453b8a7635da086c707021a05a40b58cf88e0f058c0ae81611a01043669181671af5028e08680a28dc73614695814d1b690f161e283a68a77059c68f40a3814635640878d78846314ec62441278afa08c2054c0af015102ce05980a8821b044c08640b381661b8a085c117024d028e08a81130216366a050c0a31a7e028468f44d58cfa1352086c119021a356a054cdc90eea352a051c0a9014633ca234c3d71e510e7613e827f08d20e741bf46e3814a3502198c6e31caa0ac2055c0a5015633c201fc03f0661035606a81068e0b138427d89d88e03143c28389d88da309343a3403d85f20daa01cc03d007234f20afcc87004905260bd815f0291054e0a7815319f105ee491817a8007092c00140d381a61b4237fc50b13890db617e836c8dfb12c474946f9825a02fc07944f7808213da08bc117023604746bc43f7817a0f241fb46f78172010409880f28deb04bc25f46f39ad236b40ac8d148dc707240fc46d986762602369c27104ea2932360c9c70a2a273a35ac66f0cd619b455346ab95ce141c5774699829a051c6be46818d02341c0a88d188d0305540b38d6e833f010c02282d0816f3bec0cf8199016e01ba10bc045042e01ba0b2c16502be360a2afc5150a2e26a22aec55f0aba3842154c2fd11d20aa40308c988cff0d0449f46799a5e36440ac8dcc8cd32a5c19e8b5a8cc32acc19e8bc68c8b19ec7f1869e870f0e1c57b8ab7067628e21c3c38714160d045404387867e0cf44ff430b8a220c2a040c8a301010a8e1518f5f028502060408387175d18ce108810f014a0ecc4894619950e09bc529461789e603e40d783708c1b06bc0d984f2837714a42b641b9837606e430684f30ace184a306c1bb0372116c27984490c25177e225844901f20dc214fc5ab053d177633a81e7072a1e543b844d581e20bb4350431984460cfc187428987ca135209cc28902720c622edc5ef1fd917260fa8215042e1a822cfcd9708fa167a2e3c21b043a07a22e1c6e1167116c63708ba4832709c40c945af8a1e14545d6459b90a20cf41a089f8846f08943224137817a08dc03ec07d1ee9024e0638136810b13d446a400584f20aaa001c20314d61c140498003000a02122ccc33f1b49165e33c85b10cb21a8220dc3c30836383a2cac2f3102d163636e8b8a8b0f19e40ea85b307221a7c24d847e8b07149c5c345818cde2af22a7cb4b1319149e2f589e48a4b084c2ed4099888202620f8c1f10b6e3faa290c1b3035e01ba14cc34b192a3b820dac64f053106c60d881b500dd12162f583950a3220ca1d7c1b711050b0666584550a320e5433586ad0b260ebc3f786bf0f22322c1608484877b0d041de440d8a423e7a14cc02b00520c9414c41dd806616e40ee8613081a122c18086a68a3719c41ca85ed0a260f6c22a88bd081d002e00588b289ef002c5e1413d801604f2279c00b0cfd13560058a8489a3002c26a41db8016076a265c00b17fd13060058ef48957002c71f428380160a0a116c00b045912960058ee2873b002c1ce448d80163a42245c00b122911a60058e1688cf002c77c445b80163bda22cc00b17f5114e0058ce08867002c268442180163ba220ec00b08b10bd600582f48833002c355440d80161faa204c00b109510160058e1e8807002c2e343f18016398a1e6c00b1cb10096005802480df002c03743bf8c621a8a1dec1e7075d0ec630c8341067e2a0a1d7c77107573a342c9439783f6316c10b86a68727117422b83a8848b091475843878a7e198214ac1a90529021e340808686fb17cc30b42b789e60ada1adc33b0ea1030e08580c285370d7414d42ab81e20aaa158c0f105610ab607882ac868f03c42c641ef869a07bc12d42e7865a393a163c6ad058d038e32a8cf4809f00b402740c38186038a15dc46b0186042c38a41ff83fe2022157c0470086115c7ad42a18a9e376212bc5590aaa3762122c1bd1ca907a607882ae83a714a43a241a78b6e21f207cc00b0b9103ce0058a6081b708641508ef101d503462cd85dd081d027e1688cdb05a90186095809e80bf017c5e584f913e9017e27b850313c5008600e80210285017605c8e48806b03c413f82b0806716e47c6402f8016010c3e6400f8b6a1832006c051120a22da005c1d303d2003c64f832d01b6002c7ee88e3001a23fc2748826801b036c7ee81e9121e07a406d8937006a0d1c27e88c4801700340058c9f0642036c017803310fe0344442888b0b2e188458086e110f500ce017826f00c20b840d3866903d2036c2cb80f30066188458080f90dc22252017c1e9005e09bc030864900ba017c46f4061972e21244548917116e241412b405f8c9e09bc170866900ba00ce5cb8033006a23644498839048a165419d88db0b561d7202ec66903d220f45cb8033006a090c0d38831113209142ca898d08a6) (q (ReplayFast.packedGroup 6 0x1bd21a3c6b90ba60f847d841c383860d1a219c43309b115fe13c82ac893b297c24e8a62895715fc2be84ab10ad017e363805e87ef0fdc4f1443b88761ac2246c48d0559178e26b83e10129017e02f8048819f01ec067443596ce2dfc28a8b6c87ef271c28c89ac80bf0fdc02f84d1044e090404a83e1011a134c313862f086a157635885558352178a1fbc6c707ed1506384871506531c241938329149d119651c86db146d0fde1fb804888771c9c261872f09de2ba400b8aaa882311dc12744059a4605546d543f788223bbc202805f012a1424718862f0c4e0fdc0468435984e0c042a044119dde017c04a8e3108be2be4074815704fa18bc3138cc2880f2b2459780171515058e3338b9c812b11945968ff316f9017e363854706de155402f853d069e0d241278095080e0dca04ac72b02c60252204c6dd0dbe2e8a091cae30d55035609182f301a901fe21e807e86270cfc1894407887610d407c43c98fc6294c1938a7881d702f471a405f8e72155402f844708861d5471880eb01f2309a075c05f07c21d54718845f0d8e10247bf837301d61d7202fcf030ec61d5402f83f70e360f2202fc7630aba1d5436384111e6a03a400c8ea1032a0d3c02f84070e0110463aa86c70eb90fde632841108110f267138ceb07ee0f2411e806d07a2006c1f38fcd1ee11d8e3aa8ffa8ebb055c38047559dde151a1e4cec119d50dfe1e483c306fd1d4607c83728e9b2e1c599877d17990e7e1cf8bda8e970bc4177806e80bf017c04e84f90e932b3c3a3cb37002e2a4204ec991013a27c202fc05f16751d164a99017141d1cf67a8807b1e911cee336866f15491ce60a0840483271acc0c941d989f22c82019c1d9006505ee35c83e30a6605ec74b47378db61ac22a0c4f30d3d0a862a082a08e63111c221806e8abb01ac4ce45558aaa15642a88dd68a8f151439842a18aba0a846ed45438d723a8a2a0c5410a8e150c6eb47338f3a2eaa398c5510ab2376a397cbaf09de278a261c4c315e91cb6520833f16051ba637489f2873b03c422b839c8e57138c27d858a8e0b29144818b0687eb183c230821682c71cac04e870509c2058a135cd8902b234b20b1c16313a906ae15983f51ca902be13580af0355027604e89f48e57264427089888e530d4c12ec2b706a60972261c4c317951c463888d831a5205346d9472793c625ec00b898a8e4b1c94124824d1a691c9669c824b1b75000e6ae8d3300063632388c7111ade051c683471182b2051468c46ff8bee1bfa374c6e91385037606e89e2812b02544ea47018e021b8436f89f48e0327c436e89f28dff16443d446e99326090c4c0458d8b1a1b7c3708b8e8b1b16345c643f380020fcc1f68bf28dab3f7c53646d38bfa402c307425d844a20ec2fe825c8bc7308c5bf442b8bf610aa2c5cbbb0b162efa2c8c3d31849130e00b8ab488830d3c177837087f71b841cf438b8bae114c39f40619aae01842eb838a86f3174c30843158c9e2972185c19d062a065a15bc5fd03c3025c664407f888201ba001c0031b0d01863e5832d066601fc369867b0322018419082b703c20c2c4dc850316250c2e36e81e1896a19ec1bc8b4b1aae12dc5be8b1b15ba27044708b830ffe078427985e507f611845118b43067e088c1854379832219642c8883706f2049c7dc42b780fe1b4c15b86dd08c90ade6ab82b71fe90fee2e08eab09ee0d4c46942b79aae0ada03fc6d300fe0ccc6ab84b70642130c38883fb0dba235a261cb4b08ee355c5be8a5f15ba2d0c4708b8704e214441fd866b10761c0451142af9c56166203fc3330dfe2d2c23b86d306420abc309883b088e140425b84b500fe0b7417f82f301f21fec40284c306b6207a03fc67b0d4218a432c807f0dd21abc36e89db12f627744d6894b070e178c33786d5116d0abe37f86d3096e0fec38f86dd09d20abc479471f8dba206a37fcd57096e0ccc37f83fb0e2330c41c5458196620cfc3cb8ebb0fea149c2c085988e1f09c43358701867e166471587968dff209427a890c871723dc02441e1896a184c6678c310c1e23dc2fd840119d63cbc03280b3047e00841c58591003e0782157c531055d0fee2dc84f3088e023430883fb0baa3d4c11f46d39aae30e232bc657098d0e761ce88668c331ac40d48b128a2f26cc4d78985002e25d2141c3e7050509f646a89b88227316c13e410b8226042a285c6d30c3102662fd809884af151412b429b8a6a0a6a068c5ed01a1132e34284ca845b1ae4116425d842e0972284c6b1052a2f22049c0930a1226cc28589aa8a13142428889d88127278c4d68517139d01de03b80928d831c3c388850109de2cf21d8c3b10d822c1419d8ac08d830ec452141ff83fe20a22afc6c10abe26ac28c89c48d8327344ec8513136506ae7be81aa82d305a44f18701139905a636087010dfd058e4bc80171311055e38f816902c6055c6af471f82d2058c6bd427d9d6207f413e82aa82cf116463b40b381661c7c68681671abd1c7e0aa815119f11c760e3823c82a708640a940cf819e050a38dc2fd06e51c660f38ea68e2b2bd41918a6c8e231c3c5a184e916a91c3e4d389b109ce26aa187c30f131902ae0b3870e814302ac050470f9a4233c468580031a3905a60b4816302a236aa132c26513690b8e1718c0686870d0c62e40b382ba052c0b08cf68157) (ReplayFast.packedGroup 6 0x22dc0f385e708150aa6193866d067e14642c982af0fda38a445b87970c3a140c5468a47072a0bf43034285850a0c9c280833f0be619b41118b41152a079c740876f1d763ae43fa859f0b310a1658684fd168909be7018e0108e6367a12ec323064206dc5aa8a5b026a3cf45f58a1b153209d418941df8a461ae43368925075e2af45c3833d08a2164c3f887ed0f62097419083231e7a29c408980f11f4a178c25281df055207343a6425d9c5209d445b8fdb147e195479e833314e1077e19981df055108e61e283a910e60e9c1c9837f0ae108be54d8b6881ab144c06a422d836e07820d2cb4314362d7422882230aea19440d241e186661c6a0e5ca3514d2064c51841bd88aa04d428981bd01a9072653a8a4103270c8c15740dd8a022dd203fc60303c100f6019807f06ae231c13e403380fe1d5c0e5803300fe0d744638e530d6100ce0e5890d045a01fc01980dd08ba00f206ec1cb15ea08b45e2807f0bc22eb409a8fdd156a09d471986b10c0a2e6c5d684550ce203745ac81c9072a1e843cf81931d721e443f3868f08fd00f619085f90a820d5c01e860f04562bfa0e5c07f045e19dc35885e109de072a117cf9d00fd08b64fe807e839706a45b641c9839603760e48b9a80ff037403f81ef9aae09f206ec07f01ba2784019881b13c60ccc0f7873681bb037471b807f13c6271c4f08965131609c4194864f0cda1abc1168169139e0abc22a894b06a618244d685f107b61cdc4e38b4b050a27741458782845b01fc4f0896513160ca435c822d045e0f844a5827d198a0d4c44b861e845b01fc4f189c713c225944c5832901ba19b47fd83f7055e252c2fe8353056e1844659860e81bb01fc4f08965012a08e406e86b100fe271c0a089cf08aa05a432789e30d5e00cc5a5819f08ee27744bd822d135908e603f89e3138e27844b2898b04e20ca404a81330c9e19b440d822f129618241fb89ad0472273c22a83db0326133a11cc4531fcd08be4f189c70cda0abc23b83f6838708a471b832d0386090203fc07f00660712116c26f058107161a48c3d05020b9c1968c4306de0dac31881af1766071441a830283e70d2404d41cb97362eb448c8b5883873cc474f805e827b04f41178bd282c73c0416d409b82823bec260407f813601fc56c8d5711a901fe03f809b1aae1ac45e488d502c62d9c5b68435026a11546718a5d064609c432482af0326288427684cf1d562c4c1ed8439167d01fe04d8d570d6214245e481a902c60d3c46b8b67038628842fe883b1d5616ac1e8807f167e14640e583e10d862964223822d0c4218a40c2874b05a9072e755842d1626072c1eb8b7903a30e54068407f869e01fa0e1cd570d6206a46718a5d06460abc282851914b22cfc2fd86c31e0a0cdc30788cb0386150a0e5ceab1baa07cc20d825a837b09c432481938d66172a06ac135123102de1af825c813700cc21285550d62026c5cd8af516fa11445e5819f156a0cf405b81bd05e902de5e58b9b0cda28dc0e888b701e219643b68a6d03262f0204dc09b0a022b6204dc0330aaa1ac424780d518720d4c0de809b0bfa3b3c0e580b70e7616bc35683ab067a19843348a9f149215dc11c85808757117c2808b3f0756160206ac033084a1554358848f070e30e401980d5190a0bf435385ab0a4d16be2808b668a4f117c2808a21001a2a7a22fc50116f1035639d8b4b01aa2a945148b99116e0d6c3b782dd1d721a9c2d5861681ab035422f850114b9117e2808a21153e117c5bc448f8066067e1a782f30d4e067c3068882884b15042128327121a1174358885d09851096247889f08ba1ac203fc53300fd0c5634886931bf50bd65e58b9b178a0d4c04d842516b2149c746858083a307445e28a3705ea180455a835b116e0b743b786a71d7232ea17acbcb146e0cfc0e88bc50cd617ac4868b9b14da0c54157867d0a0a10942d7869f0d460f8c2df809905e9185e5528a2900a22e6204dc09b0da5160633287e688f316fc30b445f84460abc2bb81e7034a11e46cb40b7990a02da22ec3210a8207be17e845d0e3505be2fe8ece816f17f417e86a706e216fc2e0900b035e05d40be816f016d01fe04d872103de1ebc03f445d8c1a1a9a18acbc5156a28dc36a822303ce16043b78eb90b3d08e622882711c8903563268314812f06cc04b80d4839719343258b76806700cc25e41c9975a144c5ac41638cc6058a045c6ff0c2100ce719808b13c6271c3368679006614143558e2f1c6e262c40d863f1296072437982af06662592045cd570092355c35586791c5e215c7bd889b0c7e220c5a585910de607ec25f812b01660d1c11c823b09b218f422f845d0396009404580948c7f0d4c31f46f38b221d42157c33f055e1f5234ccde5016519e6717889b0066062c355863f86e2164407c45c98b92164a189c5991c560c4a305c6f30d3234940a28d028bc718e4316863e82b7056c33c45c99c560c62019cd570066178c02443f9832e3f6423b8f668393355c190871b0a8100ce6ab80490b22226c71780f91aae114c7d384d1044e00cc79b809507c222ec1fc84d30c161c520b2c1c90b91056e0b28d2902b6341a39cc71b1bc903560cd80d5033918fe31d84530c7d1c36052870c8e5f09341288de2829b3704696814d1b111c9e31886a08e2b189c31786a08e130f4c37a46ab8b22))) (q (ReplayFast.packedGroup 6 0xca627a8b428623067c355888285eb0bd4178430f845e391c29f804883bf08a419681df1bba3a7c12042f58dba08ba0fbc19f0f923dec0fb42f1845e307c173c4fb045d02663028098858b10242d88ba684c70bc436e86df14e9020e29f8082844313ec2718a68838713ec06ec4e31775026604c8ed108ee1824117853f0386072411080dd0dc2098a110c22f0c1214fc23b81c30392016c2fd86110c1e0f442d58ffb0a86088416241c98dba1b7c5d18b030cda143c0e442c5845e0f2417882c505ce1b845d342f194f21b8453b42e782660b1425086490dc22c1c13883110eda1e9c17386670d2d0b9e2fd82dd05c22b0c1a78371035e05b41fa82d0858b2ce42818bda838738dc196873d0385098e1628b38838717ec35d82291cca070c196824104c63ec2162c4df1779037606e8bbe813311dc04c417b9be6377c1488d888133355c117817b013214fc12740999aae0b9c7fd83e30a660b142298141013217ec2a1860f07d62d2c11085ab0c1a03e4441837306e20c840c3842b07221b745d08aa915ca1f444828e8085cf355c7fd83e30a660b1422981410266143c33680990bf618242a1860f07d62d2c11085ab0c1a03e41b9837106420ce40c3842b07221b743dd86cd0fe21fb475c8e290fa20c3a163c6590b7a0e22149c47108fa36820bdcd57045e0a4c29983e302f60b160208047085505ee02d817a852713ec2718bbe82a305440ae814b1ac905466d481511af10a1649d815d02c233fa06fc0df0c15098626484cc84bb11141fe423983ce37b2117c03d00c608b60db81f18692077e196836e8397180c13041bd8a562bf20d2cb71002e2a72031ced100c5037e365871081bb13b459d406380c617ec5d4803c80c700f4763803d01aa018a06dc48b1d55035604b8f3d061a0d4c19980b78bfa089430f8cc91ece037c11f40978e6a17f416382f100b202da031c03d00c6025c06a8aed09d22b7206ac097007a018c06e8a45174e2d8c5df80d5026a1e9475d87c7158606dc06d832106462fac53c40db826a03543d28ebb0f8e2b0c1d78bdb0cce0d3c0de80da81bb00f451a80dd026a072c0d28b4d14562e8c1ed833f06fa198c39941a5839628d433681a501aa1bac3f985930b320ce439681dd1e5a27ec3a281bc839704d451a81cb169a28ac1ed837d05260c84191815b14c5072e33681a501aa1bac3f985930b320cf41d78a02834b286c12e88ee81bb28d401e8b95146219b40e580dd1776005c4408aae81bb2d5406e832102b706dc38d40dd8cda16643f68e290fde1e443f88eb901e20cfc1118e810f2e2abc30e84d50b0e16ac3f38bb6812f00f404b80dc81fb094420a40dd89de03f403180dc81fb13bc031850101c71b6c5b84097807a018c04b80e309de2bba071c09700c6038c2778ae081c7025c03183af01c613bc53f83291411038e3368b7b15a6281c53e851506821b343f88eb909d62b142228b4b131a3eac028409780c6025c27780dc812f0ebc03181b701fa025c1428b4b0d6a038c2828fe081fb19b4360851901c613bc2808a1e81c70c9c47785990fda38a445b85011539025e2778a2680c7025c07e8063185a2cec27f8b8e81b73cb453c4063985a03f40318acf09fe2b72031cc2d01b6018c0ad874701c608bc2968ba281c707741eb866d0a3216643f882c5034a0c8c0718017039208ac5e841a58a3219b42cc87ed1c521fc41eb81a483bb280c00b8a40834b0abc45b82c501c7292c1158ab880c706dc0318a2b16d60cfc071832106462fac53140e3869e038c7968a6281c709c43ea876d0ea63b0c0714063836e148c06d806304720d3c61681a50a3207740f88e0703be0e54190832317d629c20f8c33f09fe288a0efc5191b9e381c3f0814b03e1077628c8a1716660cfc75b41a5985a2d0c27f8b0a82b71f5c5af40db985a06dc29183af06be0ce406d8b4d14562c8455483d704ea056c19083230e36298a0adc8ed0f2e1dbc16281dd173d036e291835f06720ebc61681b702b606941908323045a0b9c28c8c2d036e148c35c80db0e36077c1de89fa85cf1c6c525422d86421c6c52d41a58cda06941eb85930fe21fb4714822d08a20b9c16288b7157222240ee42e7909a280c13a81dd1fb6194451d422d944622dc55041a5919a2a640ee81a482b70ebc5858a91142e164c3f68e29045a22dc1918a5681fb025c61682f501fa056c2808ade82b70d7417340db8bee15ec30888cb1fee0dcc09b80db02b50d76281835c86bf06dc7d685df08ce184c7b7885886bb2b1c53d8ac5140a0ca61de854e85eb03f429181b7075e3f84173850315a10b9e28186db159903f607e8097812e148c0db886885b7146419e85931b9e36543f6814512390b1e0db844105e20b062458610812f148c2fe81b70e6a0d4c18080971f5a13cc30740fd81fa148c0db8fe1050b140c2808b0e81fb03f429181b71fc2140c2808a1283e30cfc2e440fd850a148c0db8fe105b60b1c28185011639018e0db834f03e2018c07e8fe483e317dc34385a903e20b02163c5f50a4606dc7f08223064e19b419f85190b260abc3f887ed0db638a445b861b058e2a3c42e8a5485b7148c0db8fe105b6140c58642db8a4606dc7f086db06b10b06601848b0ae10aa60d3806e850b0c9c29181b71fc22d2c1d782850552140411186ad15462e2458e86750676) (q (ReplayFast.packedGroup 6 0x1fc3e58e7b022e092441d8a4280bb21bc1e080a0803301ec03f813d00320b9c059401980f604f4001807f00321c440a480ad06460d8c35881990d22041407f82870155006603d80b500fe04f4001886f169e04a40cc84910032062c1a9821d00ba184a05ac13d0006066c0cb8363044101ee09e856d027a000c03f807b008202d47b3811f030205ac08c864501f104663e58547170a1ac45e48119028e0a5208fc07b016a010403f82db061e040e03f87cb027a3b442a3855c80f7047c09e800300fe056433d81f10206071403d80eb170a070c0098fbe820705646ab807f023e04f400181c500f6076411a810283b3355c33d8183046a007c0ec41c5843e066a0acc07f027a0714140834f05363f040ac421f86c6055a0e2c1c500fe04f42a387cb0a11077e0988cbe838f00e423286b0831306241c3418b869e0c0a0c4c3b10dbe1b8438241879aae07b20a2c3691c9504f6768807f0a5214c4024411f9e1a000a077cb85054503b621f8568814314a405040af9ece0c3423b8c48814321bc07781df1bca03b476280a1092102b60a2818881570af437140a18d0a02b2001c003014201fc10f83708147011c0d981af079a14841e186128143000c80240298cf6309c24a40038052000c0b882f480070d4c1a78029030e060c0c5834902e201fc08f80030a7e071c0508f2701460a1429d80af015604f20e3c18b02e2071a11bc4b10f89071e7f080eb0add047e19481c702a203ac5c2801e800701fc014818b030605c41b980e106920d3c0c387cb023e3c9c00140e180c21f12001c50901460284131858d01c204f42a6800304d504f66bb8d791aea34c43868d58823f0d24014817106e60d3c0c1818b00fe1f2c09e8461017a18442fb811f05e104f6014818b1c6a01fc5c28048823f19ec030813c805301fc014821f023d07d60fa86c4843f06bc0db86c3066e0dac0bf817703eb05ac2c88656831b2b0c56086e1156d054618881f4823f07b401441159fe21ac201cc1150072290208ac6df0dc22912085cedd0e7e38b4054c379196630c201cc6dd148500a61b9833700fe3fe417b837106a60d3c1a483730f9600a40228329038e02f41fc80ff0152164415481fd0036023c2228038815301fc3e5856d046e0b82014c37300fe3fe417b802901521644085804301fe21bc059823b017a01bc10f84a918ea3f84266410b81520bdc1fc8698815300a41b8834900fe3fe417b834f0f9615b42a38347008603fc43780b3017a02a41e1845b05c102a62b6848705c100a61b98371069201fc7fc82f7069e1f2c308856f0bf617dc014803980c20b82014c56f06e20d3c1a4837300fe1f2c2a3834710de06346d38151021602cc08f80a9041a02bc11d80390052244c6e988a502290d1e3e285088653184430985f70dad0c8e2a68549031108de1a28396838f071c11b8311834e07f217bc07f0a5214c417b830f9aae012217bc37100fe14a42988373069e0d243e5833705c10bd619b8372838f071c7e942f19eba0a8428440a7842a029a0eeca4503ba283a03ec0bd00f90b9e33d80ec85c31cac21d41938492064a16dc73f07160d1a165cde91bea092c6a8409f8d12027a14dc105069e065211ac531170a0a8404a422190de05220fbc5d7068d077e4378f27032d045e08b8bfc82733bec09c831b07363e2a0ecc491008e10720b5c6210c4e124a015c70b02d61012014c029005635ca0e4c105069e06720accfad020a1a240e44103833a066c0818fbe828f0d247d686e5065a310c2d08631083905160a28d05028e35b20a2c159028a345a08bc11719f6051c6b0411782b20514687411587760ed46e8410b8216045c08a41c98dca070a0a7cd93029e371a08cc689050201ec0e141159b96045408c8d808387007c20e81030285070625b84b500dd064e1268d4481f7070438e40ed81de03b46f280fa827b12443548493078e1a9205bce0508ea368a048cde11a91021627d81d881072da429f808480ff3b44041807f045e1784110408380fe024411785e10105024603f822f01220b9c27183571d7a08bc05b81930386192425085e11fba2edc5768aaf06460b8409e835b0b5620ec51841c38bc22eea0c9c29b176104f633387e70f1a1a5a05bc3570cee3e045d84099976a2ab42c082cb145d024604c822f065201fc04c822f0dc2178471984e316a501fe117807f0122298c36e8a64812301fc04c822f05ce29e452d8091016e29441318b4b14e20e54287866d093a297c2288e41090a1e442d587ef107616644fd40b794f214fc1318221169629c41a48141027a08cc4fd81f7077a292a048c07f05ce08bc52b84f114bd01fe1178091058a024404c822f0a7e0b9c17886df12622d7c0c981c916060d4c2fe832300fe183c75583d1088e02dc10e8f0f0e9639b42908abf05b6239c29e40b786a60dc40d7872880ff0d4c4988b37107616ac2188bd50b6e16d42908371016e01fc3a54193845e1b7c0c984f503860d240f9814107c2238421941938692077a048c099045e14fc18782f101220bd43e78ae516960bdc0c98a2b062217f41a988ed046a11e430743418082011412d4091845e0c3c17886dd0a1e19b429f83410be20d740c98b4b09ea2e1c51183950b020d4c2fe883b1d561ef4188900b085a1e1c048841286bb08bc27a8adc8683026411782f10dba) (ReplayFast.packedGroup 6 0xc6331866d139100be175857e804f0a0c26d40198c520efa005c23701c1001e25a8006801314342ee400782d61912000c04b001215ec0268001008a011c07f8007199a2424782892509f6207a003c00101d2000402a8059009a00242638027016202bc2a988d6800300041c0802f02be002c1e7804d00123ce4000803100b631dc1dc800b070200bc0af83cf07d2013400485d70af615f460e84c708d60424098812518c2001c61a83dd0422013c00c811f0075016e005804d001231d402e40319cee00041c0802f009a002c1f4815f079e00c4004804d00020e04017800b0242057a018c0790012000463a84c700ba049422c8c33189611ac07282bb19de1224672402f809a01c400485790af6045401784f909e2016c01840718016013400484bd1eba31d402e8c7700e633a4200852f00e101ce004800107da155c30c405d80123ab202dc5790af63c52018c009137d00be02d84f5018a00244d0400b809a00242bd8579001600bc08a400b80160134004816718ee00c413e400b809a002400083810af615f402e83e902be110c1ee8f0f11a20e8c01780ad00161ac40d48b79167e01cc1ba804f072a01e41db8c7080e7337c34a8cb880bb0134782802f012901367828ea9009a11142b0807280b700242bc857b162901362b685730a460132016c8210dc2206a013c1eb001203fc02380430af215ec4098821103a207c2d682668017017463f820d1905002603a802d0012159c02d400980020e040af800b00a6004401385d700120fcc405405b80b6002a03ac00b03d6011c021802d004e00041c0881300ea03bc2b2815f01d503be005802d00b7009c31685cf1036355c069805b1049002e0168ea901de04bc05f800a81df3a3c0168ea9017e03bc1e780f881df00b40968ea9017e03cc422405b8dba016a058c0b1000100b62e7860f01de3e0c01640738bae18e403940eb800215e407540ef805a355c0778061113612ac02440ef805a15ec2be806115b6009c2e785d70c72355c754856109a61f742bd84cd05ca099421b855f18161b02030c4b100c100b60168e8e80bb08141018c9c805b046c01640318aa633b2016c02d005f15642a88c70805b01740178027000200b42bc857b1372276c40c89dd00620e0c03c82fd0b4a0bcc0d68f2312ca25ec0f281cf18f102c6231846b185d01c6782824e805f18b431286a31d520c0421680270c5a15ec312869f108616ac10e8bdf0896111424580b1005e207c0f58813101a202c3388071072a0f5c06840eb903a203c1c2880a815b03ac1478c7080bb3cfc7a2403180020e0447840278062000c31d802705fa31a431686250d4203a43064027806203bc01380610c5a18941b487090d4100c607780310e7203bc018812b1d520f3c0138061097d00c607780311d52173c31d805d02220ab202ec0ad006303bc0138ea9079e018459a80310476226c1a180010af615f456d811f075a12fc0928f1b000e0424000802d0f820174489411f98da0574615411d84360aaa02ec11f00b9046e17e8f0c81df18b464c800281d7047408d8c6080bb31ec64e4027804e00041c085d707fe18e402e84d30c4a0802067c29d047d009e01384b1015502be15c8c70804f017431c862d01de009c24980ab8a7e08ba02ec05d015e02ac06740af8b9e02bc2b08610815f03ac2ec80af0c760c74312862d0d460d8c18f40eb80ba03aa08fc209040631e2077cd5710ae173c76484cc81d7173c2b98ec901d5033e0778be702aa3132057c53f0a52018a055c0310c5a18947b08e3b0d4501762b18001070215940af8f050ba2175c31c84d9099900d60158f35005606140598156805700ac02e80b3006a1adc05580af046102ae0ab86b7023e065201ac003016617e401a80ab147900d62fc86b70a6a033c7df8035026e184208ac6b1035209ca057ccc5044a02ba02ec0b3022a055c074805d000614c407886c5009103a600980e882531644262411581663bba002ce19000a0b443438fe88207045408186e10dba24d2081c9390dbe24c2015c0b3020600aa08fc6cf054a0dca08cc2eb0009045e037839903f1040e08180b31c760dca081c0b3021903fe02c8057123503be0a5816117c903a602a80e881530f8405440df8dbe0fea060c0f10c6209e474240b9831a1b7436f8abe816b1b8458240b38666000a057c5d300fa0de2056c5cf1d963c6430740ab8d7603ac11482d881471b745af407f82c60b52018cf09006101ae035806d0605017e3a48b3a80bb12f402f40199cce0e8a001c003030e0062001c01900060d9c0db807f027a0174082868905de3ff4060852101231644051849080f7064c048405d8006051400cc07f003201742588061027a0b9c086800305fe055c25a813106de0d2403d80bd01de03aa03dc05d0032000c34e861280bb000c00c8131027a017403d856f0dee13dc10c887100ba02bc03dc003003201fc09e813103923d5c181821910e2000c09e805d1e1a15bc0e2844501d5017600181df003304f42b6801900fe04f402e8181020619ec6ab849308ae012202ec0030032223c03f87cb00f604f40ac8d5700ba060c3ac86e70d9630e2050c18306dd01760ce83630219006603f807b027a000c05a8041003215c405c805d029202b41b1819901fe03cc05586910bbe000c0a482e306c6182c09e80df0332)))) (q (q (ReplayFast.packedGroup 6 0x12bc3dc84b10936406c28e8ed708ae16ac768811f17be16ec02b80db005a03bc02783790bd2136c099807902860c840a3837105ba3d5c15a86891cfa04141c883a3004601fc1368149132627bc04389a51366088c2bb85e708d1052633186970fbe1f6475c8e2909460c644c64147869e04aa0a1c5bb06e6062c1b7407980f204ae04e86db0dd1047e80d84b1084e019410d84571dae147444e84d31c6a3eea08bced10962045c1ac89f0822f12c40818ed713aa139c086ced113e1021e4bf808713e9040e08187b91385040e25889bf1da21b6c4e0403f807e1d92002c005028d03fe002814881b7001406d40f9800a047a075c00501d50176002805c81df00141604027800a009a00ec005003903a6002848c81c3001437c40ad800a045a047c005038101be002852080b3001423c4057800a06c202ac0050551014e002839c809b0014398404b800a06e2023c0050c1901160028206808700142794041800a0a2201bc00509a100ce00281da805b0014245402b800a116a012c005084100660028024802b00140374013800a03e2008c31d06ce0062002c005036e0042002c015000a1af4081802d002200cc117800305fa328c030801302fe00aa019c02d09f60012015c67b164e03a431e82ac802703fc0164011802200b401580130006014c02a805700b20a8c195834901de3eb2008c05300aa015c015802d00b2004c15180110082010c02680470616023c01b4013800a00b427d85010a0600cc09288b900260972019c02d000a140c28083e11171004e02981f700263cc402a8059120e1114046856a802700b4026802d002614c40194013808a00540168005002613ec48840138026011e29f802b005a0154029805700b201341178fad1dae0d2415140138a7e00ac00a802d00a600440208043011e01341178111126a03a44728013111a090c45a830b0219004e01680030026004414080790285011636e8004805700b40218041032e013401581e1000500de074810c802b3b1c7398005005a13ec0954005800a04840164005800a355c456804703aa066c016805300820054099813511fa1784001833305fa0784025836b036e05fc085814b1f1602b200ac19b000a355c426804703aa249445687f9005a011401b80410086000c19982fd03c2012c1b58171111206148098dbd1b3234d46db86331b710016070819b109a22b401680150086000c0ce8333000a22240c9833b127218140b188cc833b0d5c1a7819312710386070802c83370d4c1a041998e2a09a20cac6dd0249064e44488ad002e24c20c6c321055d012e33e804a830b213449281e71111058e1a0884d008e01142ff8d8f1fba24944768889072a08e2025c04500860bb4025402d805a3b44412402d805a20a438f81b7030a3eb40b1834f1009058e02081850086065c0998fad008e10a4406802d10520ad41a48353101207fc05b811102c614644094185832614a429585231026203440a8185031a0ebc4104185805a20a40238195030a207a0cac805005a20a41de87fd09d60c344054193903600b436e8828831b00b436d8828830b075436d8820805b0d5c2fc88c71c4200b20c0c6730bb505ae00180b682cf1b840b040fd844603f20b1c2750cde0c4a0b0c00312d5057e195800282bb0184263415987a2085a01fc211007d055e2c18b8e828b023426641318ce60512046c4451dce17042df808d09621bf42948131036102367198157075e3b9c2df85c1088a3bac055815d08ee0564046841882bb111423b8159036215ca0acc805103e20344148813077a3aac05b41579dce16e41c6415592fe27d44e589b1077a27b20a5c8ed109a24e44668925077a22220a4c1b906e5051e1e9844d00dd05162f781e70b3904f63708a0a826f1ac40d481248263010c416412b8a7200f2092c12516fe1f2c01e41258d923e6c35e855d007a04ac0928a5d01e2235c33d86a10d4617040e081b31d0d04ae09282fd14b90496146812481fb19c407e40758cf601d2092c0031371047e22b82890e7d0216042853f045e265a042c997163e047c042412195d6000a08fc0e1132d03ce05980f281fb0e542bb86b308aa0f6c3158ea70e9e1e0407e85c4822b17844ea40b7816e2554027894b0dba1b7c08a8952823701841b540b79fba02da08acd5712a102de05b804f12963e7c29a894909ba251205bc0b712a1013e769804f128e1f2c0888ef312a904460db85290221013e7668ed31de60ebc336893f0d66314c75a893d009e09d400b8951022a1414291852b1292250c22a8bab0fde1e44578828b0aea253c2d3894c822b3b4c0db89410add0446258856c81e7000c0798ce303d9042658186df160d0016175800481ff000c17e836a81e7013401a871b000503be1b68034806300c44e6866713e503ae078867b05fa326435084b709e5039e1e982590845039602789550db2264a027c04f12e20cfc49e40e199c6000a062c1a515ad016e02d89828183261c4bb8017137d02de4a2893f048624f2058c26f052602da03ec67103a10006000807c8057000401540af8002030201ac001006902b60008542812b000474240798002039a03ac0010e8101ce0008cc480e3000474d405d85f20bec245405b92e6005c4d0404f867a19fa026c53f0a5208ba00ec01d00460f94201404b84f20b5a01dc48117b1) (q (ReplayFast.packedGroup 6 0x8f40128281025a0d9c10c8c3d060500b61408229030e00941b38c3d02a608f2012c34906d5001e0128531000e2272012c67b01f2049408b400788ae14c403a8006804728cc2838a2c80430094011804b004216cc01680c90689012e6ab808d04c1008e0128d57011a012c0118b8f081a1332011cd57004602140a240239aae00940258b870bd600b40888b6b0ce20234011868d0a7e2d0c1eb83950a3201f42d585b9071e39bc3f380d117061edc1f683ef085e1eac6fe85850b121854329820b095a20ca03ec613005a355c088802500962dac5c38671011a008c216843f16860f5c1ca85ed03462e3c28c807d081e16ac3c187850d4e04f43c88e8b0fe2126c3b881570906078c19c82c31c362a82025c025011a008c2758021010a012c2d5802d01921a9a042c111087e17ec28f829701da3e9c07383a48097009404680ab022226d401184eb004210344e189bd0bce0b344d387d10a320f5c3db807d0d7e1eac21683ed0b0a184c2dc89ba804b012c0168d57011a00942b6856f0896030c266402d8096044418082ff01ee00b47b78572804b012c76d802b004a1cd42d980848193184c6188198810b355c04681110a46068c064808501c2139c7e88a89142a2c941de8b0881ef0c04016861281c302145858b3b1522285c1de8b328193139427e811b172a2efc5188b55077a2aba061c4bb008630c425c84d300261c52055c5030a02008a00bc1110155003e4af800f12c6139c768896c801f05044b780170db6003c4b681bd028225bc07b801782c2005c6ab896c802f05044b781610d7a049c4af400f829225b4070814112de03dc0a4896d0276256c0a0896f0d861884320865d12be259c0a583e5001e030c4ac8017022a255a061c1491d4a25b2007c3850bca15d40a0896f0cc625741eb85f10d5e258428c8451093e196c4b4800f07423e3c2d584a70f5a1ecc3f4877f0dde1bec3c5859306ee0c2415f80c9037e09dc23687130185052e0a4896d0a463aca09dc14912da355c0b0813b0d8505260a0896f0142257c35e8e23028225bc04686db02c105060a085f91c4201220a0ced112da38cc0b3413b9da225b431386db12de304409cc6e10091049e4b686dd0092023471140a18dba012203ac0610cf6124c0b6856d024a000c2a38048800f19ec22b853100560284249807f000e05c41a98bf906e604e403a40a182da0282003c02b0cf6050422b85310d7201fc792818302e2001c1b9869b024d01d634d8074822f19ec09d8c990112390c25a844d00de1c6a070cd5702c101a62ba864f04e21acc22886fb01c100ae2ca802b1106067c2c8806e805701b403280690b8200ac3098117110503ae19982fd06e6012c02381b30d4e03ac355400d9326260400689ee828f37bc6fc824b1aa9050e0a18e0b0a9238220a1c55b0a96383209ec6290e4d04e6314816480af0d4402b40278c7a009a057c637015d04ae29b8138821317ec1fa40e98006038e38080488147038c36f80a2816b042436e80b4817302e455a8737156d00ee01d8bd480e303c435c807101d104960308ca2823f09fc155411b8236008427e8bb6823713942758b86822f040c2b3812f02b9040e1e785670de9001e24c80070745012608181ef0091040e01e8531170a04942278102822b007c7e0410383de2782062c0c513b103fe07f86b109c2045207fc6e104f903be07f8103138e03bc4e440ff81fe38cc4e6410381fe3b1c4e640ff9da2272c36d89c90dba271c0468c5f136903be3708ed11395038e5b086e116c5031600180c51da2139c4fa40e184e20c9460c40c58006270a043c16b010e338c5074087810e04f429f80c501c2283c36180f102d5038604386e10db6282c3dc8a10810f28347198a11010e282c07086dd141d03866ab8a0c810f14fc04380c580c602da043c111141901fe08d8061096a1a740098efd0c25016e11381d6809f000c0b440238046338c0274023963601fc58c80231d8e016a03fc05b022214fc117899480b72c6c09284fb1329013e0018994801f17dc224800e80471b6c58e402180fe008c0108b751c66021c5b8402381c2008602d86c70042013c011815b018903867638b7481b717ec3d1407996920384667405b936e036c001805b05320bf46ab8b7500f203fc092405b8006338c0718b7500b62dc2071cb7100060d2c60d85d51c42021a06dc15f136d021e04381250dc22dca043c3571f4601fe05989b680f314fc010405b8db62dca02bc683083d013e5b983af01c5008e00189b6804306545b9401f845a007c0d384b3095e007c2fb891f0029007e08184b309621ee408b8023003e0c342fe80ef009e1ba401084e500b5013e1a685fd05de0dc42b38610803f008c08b84b30f72040c258801f0c26159c0168561009e1104010404f8882013c374401f803e008c08b87b9020612c429481b710b20d3c3748021009f13947f0805a804326241218978803f008400f81170f7212c41b483631f86013a010c4af00420dac1b7821d00ad008608b84af0f7212c41a786e9036e0dcc3cd8e4d0041007e08b84af0f7212c40db801f06e60dbc3cd834f1c9a04aa010c6db0139007e0db801f06e20d3c3dc811709621ba436d83370139007e011801f1d5e008408b87b9095e12c41b18bdf0746074c027c6e91eae1b6c671809c8047040c08b86470966) (ReplayFast.packedGroup 6 0x1d4c0da804b00722602025c6dd01d6000c4f7403f805e1b8436e8223048e0c14526859b10d629cc45b85ef03ce19cc004835b04a61dbc6cb820f0e863ae4087825503020ba4052803e807b0c1407586bd109d002619d82750dc2088c2f7875f1922404c09881e700a2043c10682e9018e1edc3df87611c521bb438187170e4622dc12a80f5064e0294709800900ed00e63ad82710bde088c0f3867306b6094c64580510302365c12a82c9041a0b7c06580a508f60ecc378402f80563f7437086dd13e60d3c7968002805b1f1c75f8e9c804f154428d401587a202fc00a40238baa033c120400b80c6001600581b70366001429880270046042a013c027000a14c43e5800b003206dc0d781f501d1009e00380058f96002c0db81af0366009c00280030092355c06286dd13ae13744e040058cf60bf464c8089011e001410d804a804f009c3e5800b036e06bc0d9802d1da203a2016c65f0b4602b40a882131c39009e00587cb005a06dc01780270dd2000c67182e0805f1f2c00581b70cbe0d3c24b879301d100b60db83491d4a0dac04280e8804f04dc36f86dd004e0374380402799c6000c06084dd13a9008e0b8836b05f2009a005c36900160184006c0470d4d002e0db80b300920d946c78701007201bc005817d0a0a06dc05983651b1e0da41908019035e06cc19a832f005a01240118591073202dc04f802f01ca003418a89f28073002c0be85310a0a06dc059804906ca363c19081af0366008c05b8701066a0cbc01681a7018a00be36f898f0e1e27aa005c3370015009e00c809100dd002e1b48019001606dc059804906ca363c380402384b6029c41d4019836e05b40ba81770072013c12d8019020a008c0138d8f005e000c13d8335024a0622017c5450091009e0118019020a05d40bb804f04b600e40b68179036e009c73980e503e604ac049402782ee0dac0b6800304f60064082817502ee013c12d8039036e0bf46c78ce30311008e00c810502ea05dc027825b007205b40bc81b700ea02dc00180f104f6008c1b582fd1b1e1b140c4402382da05d40bb804f04b605e401c8075016e000c13d8019020a06dc19a81251b1e062200cc17502ee013c12d803902f206bc00c802300ea02dc00180af007a06bc0ba8177009e096c0bc8039004601d405b8003015e00640db81a100ae01e408c4023804601fc0354023804e00640b681b7035e008c00180af005e00f606682b106d207a2017c1b702f205b40138023000600640d98119066a0192013c1b7007a013c0bb8179035e189c31a863d0c5e02540d082d3083e0da400183610d8a1c0200cc1b7007a05d40bb804f04b600e40b6817900da00bc00c80b7003a01fc0b480230136009c31780ef05a6143c1b48993060e01ea03fc17906c1008e01e81691c4a023200cc02f00da04040db803d02ea05dc027825b007205b40bc800304f6015c20f862f00460064091801d060e0ccc03d401d8e4a36dc1288d368033000c00e84db07ce3e9400c40238046389403f8a2d0a1a287203fc50f0a222862017c06d02ea05dc027825b007205e403a80b700060bac01782a706d500be0368177009e05d412d8179007201d405b80031cae015c0db802f00f30cd40e3406d82ea05dc027825b007205b40bc81af019a01ac03a80b7000609ec043806d00f205346e0823b060e37da03cc0b7019a01e411d868080f303c405b810701ae033463480790d8a02aa03ccdeb1b8a080c368406d9a761734183823b1aa501ae0d7810701b206dc01c816d02f201b400186cb1ce601ac4e6406d82da06bc08380d7019a06dc0ba8177009e00e40bc806d18d239cc13d80f1007a096c05d83b080db05b413d81af020e03640db817502ee013c01c817903660cd40368cab00c901b6739825b0311013e03c8333009d01ae001806b0091013e0bc8e7302ee05d446981b7000621bc016806d00f20da401c817702ea05b40bc8eb101ca02dc064832f03e608cc074804f03fa01841a2406d80f20da401c817502f206dc0d7810506c200f40368003005a21bc05480b7018603bc03f808101930324126817a8193353c69982911a85030e1b482b30a4a0cdc2cb80e8815305dc0ba88d2814f0564755407982ee01e4167836a80f305dc0ba80fb014e0daa035c04f0a1e143471289b2807300e4035800300db06cc054807d00da05dc0ba82f905d63cd419880790732072c7c8403980d6000c0d980a900fa0bf40b680f100da05dc0ba8179036e3cd409b88cf04b61b1401c8147059616442a4814e81771b1406f40ab810e0c9c46781dc815301b40bb836a811b03bc040c50f07a901ae036806b016e05d40bb81b3035e05e40db8049010215140a3408186d608541f882cf03f60e647c8406b82ee0dac0db804902ea05e40d781b306aa096c10a83f1059e020403582fd0e0101ae0358047107502066ab8ce3060501b619b806c80ff2d4421e810880db05dc0bc88cf036606bc0db817706d20ccc074804700861a9c03f810280cb0194712841080cb020405484da808b01b403285c7002a011408e408586ce01e4448407d85f60be400a40758e5e351c1248d4c8047008c2878e148087010c309404b823e39fa016c003001d00963928dbe8023188c114802d004a004405d823d1d3e0d2418b8c3d06d6315416380128023004418d40258452))) (q (q (ReplayFast.packedGroup 5 0x27642af845507b600744c0802913de025442e800e80530094009801b000227643c785f71d9213ac4d2401d936617d4111878f0d6609d400e85f71fee3b244f4858f1d3100764d985f513de007438c401b802600840038001004a11bc00d86e880430354009c001004a001c4f981390f1d001e0108049004a00043c7804b0072004c05b400180560094025800117be06dc06a80b70446008404085170db625f401483bd00c227ac2fb8032800300ac012804901221b740c8800700020d4c122861e805719b4012804b005602440248bdf007a1b6c01b89ae807b0094015809100922f7c336804b007a00de28c834f012e217477680b7031a003a00dc523005606dc76d80370ade230c00d8ea10f5d00a619e89a31d0100962fc80250052388407f40298c0a00f41ab8ebd007e0e542f683df0092143401285e1021a015c25084550a3620cc216829e804b19dc004c0210012001c009c35310760adc02c40079c661e3c015804f0cde012402580b7000e03bc28785990fe23ae45a5803f010a036c0284007800e015c26e802480130084024804b0026002405b401380d203bc02385fd0056064441d85bf0b8216cc75580730002105c1bd81ab0026023c12f8487031e00a2034c04b00420264719807f13d2012400480b7008e003c01589810cea064400081cd00d2270a023c089008e078203fce3300562604025865902de16e47fb80b70d4202244f782dd00fe0d6a04cc0210141012e02580990042012200fc01f0375012e4c780990092012c36d8ec71325026604d898f013238cc4c9409b8dc2012a04cc6dd0095020e4e48083045d0256192864f04e203f2000c5fd044a3aac0008b568087040c0218128806f148c01b40939da2038a01dced1007502467688700811b3b4405a40879da2028a042ced102a90206768809c80ff3b44427405f9da2017a03dced10b1501e676881c680ef3b4405c40759da20772037ced1031101b676882c480d73b441cf40659da2130a031ced101bd0186768870680af3b444eb404f9da225fa025ced1132100fe76889ec807b3b444d8402f9da22efa012ced1138100764d989ef072a2732004c53f005e00e401e8009003a0cec45b876f1d7203fc30287cb0dc214fc2f083571d7a009409a8b9301322d4a012c8cf016600d40b98dc2803b00f401c802f0dc2091c4be80030bc20d5c7398aad01663af41b78135022605f40b9801d00490026370803d00720c9c41f85ab005e25f4192835700123af44f5403d9c6600e601c86e10dba280201ccb4b005e03ac0018305048e039407586dd005e00f401f864f00060c1428586ad0f2e1dbc3b687431d72) (ReplayFast.packedGroup 4 0x131200ec08d0c2616ac30885f709c600ec03d901300a204cc745806300d63b743f7801c801f04dc00a800b004a03cc00f800f02863aac037401f8006006415082fb197d002e005801f00360dba00fc0150006002c00c82fb05f2013401a802506c60d4c0158067017a00a401084e300f6000c17d822b00b6008c30785470f36007c2624029804a0054014402b802a000c00c82fb05f2013401a802500fa0f3c2a380298d62019428184068033006c1b9400b8036005400280070016009403b801909f2004a013c1350a0e0f640164019800603cc005800500da02340d981af003210b423b844300aa021c1d3807d0d1602c41b5832706a605c403a803b00e2009c1de802e802b000c2fc8e73006a02cc06981af0c1e18c400a8610804b2174001401380be004c2e1401d803a020a000c0110001007e22b86b901e217dc342886701f2010413f813f00e6132a008c01b069200441b7401b86660cb40014009866608ac1b98bb300ba022c2b940038006000600087cb00360004004801f01250026000867b0011002e005801a80230cb40084015808a0052010c0790072023200ec66d0a1e166200dc0050001004e36d8af2801f0014003c1b3036e04bc021400181de0094000878f000e27cc321846f0062012c0098bdf1366008405b85f50036)) (q (ReplayFast.packedGroup 2 0xc38d8008800b000c0db8005000e002c17e800c8013002c0088003002e0022005c137002a003c1a980790016009403b808d004200740798013003201ec0138257000a01b200cc025002a01dc005800f06a601e401080f3011a184c2d583790006135c0998171027e404c00c82a100760bec2c883cb00a6) (ReplayFast.packedGroup 0 0x4090801b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23811 : (runProg 6 (evenMask 217) (s23811,get4 s23811 0) p23811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h96 h106 h120
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23811 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3987 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5219,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6042,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u117 Z2844 117),Z7749,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4348,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),Z5424,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R Z6404 u88 88),Z2212,Z2212⟩,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z531 79),Z4648,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 Z1439 96),Z5580,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2367 46),Z6738,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3380⟩,⟨⟨(R u79 Z742 79),(R Z4812 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z5776 u106 106),Z1712,Z1712⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4040 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5270 u106 106),Z1023,Z1023⟩,⟨Z2021,(R Z6122 u88 88),Z2021,Z2021⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z335 4),Z4398,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z5471 u106 106),Z1328,Z1328⟩,⟨Z2248,(R Z6458 u88 88),Z2248,Z2248⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z577 68),Z4698,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,Z5678,Z1500,Z1500⟩,⟨Z2430,Z6782,Z2430,Z2430⟩,Z3430⟩,⟨⟨Z758,(R Z4846 u78 78),Z758,Z758⟩,⟨Z1813,Z5809,Z1813,Z1813⟩,⟨Z2660,Z7252,Z2660,Z2660⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4230,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5310,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u120 Z2066 120),Z6206,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z2946⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨Z1355,Z5507,Z1355,Z1355⟩,⟨(R Z2291 u106 106),Z6538,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u64 (R u46 Z3174 46) 64)⟩,⟨⟨(R u79 Z641 79),(R Z4772 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1571,(R Z5712 u106 106),Z1571,Z1571⟩,⟨(R u46 Z2455 46),Z6940,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3539⟩,⟨⟨(R u65 Z840 65),(R (R Z4866 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5841,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2710 120),(R Z7340 u88 88),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4292,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1179 u88 88),Z5382,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u46 Z2141 46),Z6306,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 Z2981 121)⟩,⟨⟨Z459,(R Z4584 u106 106),Z459,Z459⟩,⟨Z1398,Z5551,Z1398,Z1398⟩,⟨(R u46 Z2351 46),Z6642,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u46 Z667 46),(R Z4790 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u79 Z1598 79),Z5751,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2485,Z7055,Z2485,Z2485⟩,Z3581⟩,⟨⟨Z914,(R Z4887 u78 78),Z914,Z914⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7568 u88 88),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3996 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z5227,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,(R Z6054 u88 88),Z1986,Z1986⟩,⟨(R u117 Z2848 117),Z7782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z250,Z4364,Z250,Z250⟩,⟨(R u121 Z1280 121),Z5446,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6414,Z2220,Z2220⟩,(R u121 Z3041 121)⟩,⟨⟨Z546,Z4656,Z546,Z546⟩,⟨Z1458,Z5655,Z1458,Z1458⟩,⟨Z2403,Z6746,Z2403,Z2403⟩,Z3388⟩,⟨⟨(R u79 Z746 79),(R Z4818 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1750,(R Z5782 u106 106),Z1750,Z1750⟩,⟨Z2583,(R Z7115 u88 88),Z2583,Z2583⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5278,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2028,Z6138,Z2028,Z2028⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z345 4),Z4410,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,Z5479,Z1335,Z1335⟩,⟨Z2264,(R Z6466 u88 88),Z2264,Z2264⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z586 68),Z4706,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1519,Z5686,Z1519,Z1519⟩,⟨(R u79 Z2434 79),Z6790,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3471⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4850 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1817,Z5817,Z1817,Z1817⟩,⟨Z2665,Z7296,Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4242,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,Z5320,Z1134,Z1134⟩,⟨(R u120 Z2073 120),Z6224,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z401 1),Z4528,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1367,Z5525,Z1367,Z1367⟩,⟨Z2295,Z6576,Z2295,Z2295⟩,Z3211⟩,⟨⟨Z655,(R Z4776 u78 78),Z655,Z655⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5718,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u64 Z2460 64),(R Z6972 u88 88),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R Z4873 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z5850,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z7428 u88 88),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4308,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5395,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2151,Z6316,Z2151,Z2151⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4598,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z5559,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2355 46),Z6666,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3335⟩,⟨⟨(R u46 Z671 46),(R Z4794 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u96 Z1644 96),(R Z5758 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7059,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3589⟩,⟨⟨Z938,(R Z4893 u78 78),Z938,Z938⟩,⟨Z1924,(R Z5982 u88 88),Z1924,Z1924⟩,⟨Z2806,Z7588,Z2806,Z2806⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4013 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5234,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,Z6068,Z2001,Z2001⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),Z7834,(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z281,Z4378,Z281,Z281⟩,⟨Z1302,Z5452,Z1302,Z1302⟩,⟨Z2237,Z6424,Z2237,Z2237⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z555 4),Z4672,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R Z5664 u106 106),Z1472,Z1472⟩,⟨Z2409,(R Z6767 u88 88),Z2409,Z2409⟩,Z3417⟩,⟨⟨(R u79 Z750 79),(R Z4824 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5789,Z1765,Z1765⟩,⟨(R Z2607 u118 118),Z7134,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4198,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2032,Z6160,Z2032,Z2032⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z352 4),Z4418,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,Z5488,Z1339,Z1339⟩,⟨Z2274,(R Z6482 u88 88),Z2274,Z2274⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4724,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),Z5696,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u79 Z2440 79),Z6886,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3491⟩,⟨⟨(R u79 Z791 79),(R Z4857 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1827 4),Z5826,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z7302,Z2694,Z2694⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4252,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,Z5338,Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6262,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z421 65),Z4552,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨Z2334,Z6594,Z2334,Z2334⟩,(R Z3258 u128 128)⟩,⟨⟨(R u46 Z659 46),(R Z4781 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u96 Z1586 96),Z5725,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u64 (R u46 Z2466 46) 64),Z6992,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,Z3563⟩,⟨⟨(R Z885 u22 22),(R Z4877 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1863 68),Z5860,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),Z7463,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3839⟩⟩,⟨⟨⟨Z175,Z4316,Z175,Z175⟩,⟨(R u57 Z1242 57),Z5410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6330,Z2194,Z2194⟩,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4620,Z493,Z493⟩,⟨(R u96 Z1426 96),Z5566,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u46 Z2359 46),Z6716,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3351⟩,⟨⟨(R u79 Z734 79),(R Z4799 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R Z5765 u106 106),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z7066,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3596⟩,⟨⟨Z952,(R Z4901 u78 78),Z952,Z952⟩,⟨(R u46 Z1939 46),Z6002,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2820 53),Z7603,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4023 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z5259,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z6084,Z2008,Z2008⟩,(R u57 Z2922 57)⟩,⟨⟨(R u79 Z316 79),Z4390,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1313,Z5462,Z1313,Z1313⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,Z3092⟩,⟨⟨(R u4 Z563 4),Z4686,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,(R Z5669 u106 106),Z1496,Z1496⟩,⟨Z2418,Z6776,Z2418,Z2418⟩,Z3424⟩,⟨⟨(R u79 Z754 79),(R Z4841 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,Z5797,Z1799,Z1799⟩,⟨Z2623,Z7175,Z2623,Z2623⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4214 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1110 86),Z5297,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u120 Z2059 120),Z6184,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z367 68),(R Z4476 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z5497,Z1346,Z1346⟩,⟨Z2285,Z6506,Z2285,Z2285⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z637 79),Z4732,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1553,Z5706,Z1553,Z1553⟩,⟨(R u79 Z2446 79),Z6923,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3501⟩,⟨⟨(R u96 Z803 96),(R (R Z4861 u78 78) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1834 4),Z5831,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2703 120),Z7321,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4270,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1174,Z5365,Z1174,Z1174⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z428 65),(R Z4566 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5544 u106 106),Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6618,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3263⟩,⟨⟨Z663,(R Z4785 u78 78),Z663,Z663⟩,⟨(R u79 Z1591 79),Z5736,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 (R u46 Z2470 46) 64),Z7038,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,Z3574⟩,⟨⟨(R u86 Z897 86),(R Z4882 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1879 53),Z5868,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z7476,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4338,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1265 121),Z5417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z518 u15 15),Z4638,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1431 96),Z5575,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2363 46),Z6733,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3357⟩,⟨⟨(R u79 Z738 79),(R Z4805 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1694 65),(R Z5769 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7071,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨Z967,Z5194,Z967,Z967⟩,⟨(R (R Z1971 u110 110) u118 118),Z6020,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7657 u88 88),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3990 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5220,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z7751,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z225,Z4352,Z225,Z225⟩,⟨(R u121 Z1276 121),Z5428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2214,Z6406,Z2214,Z2214⟩,(R u121 Z3038 121)⟩,⟨⟨(R u79 Z532 79),Z4650,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1444,Z5584,Z1444,Z1444⟩,⟨(R u46 Z2368 46),Z6739,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3382⟩,⟨⟨(R u79 Z743 79),(R Z4814 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1726,(R Z5777 u106 106),Z1726,Z1726⟩,⟨Z2576,Z7079,Z2576,Z2576⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5275 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6125,Z2024,Z2024⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z339 4),Z4400,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,(R Z5472 u106 106),Z1329,Z1329⟩,⟨Z2254,(R Z6460 u88 88),Z2254,Z2254⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1506,Z5680,Z1506,Z1506⟩,⟨(R u79 Z2431 79),Z6783,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3441⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4847 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨Z2661,Z7254,Z2661,Z2661⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4232,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5311,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u120 Z2068 120),Z6208,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5508,Z1358,Z1358⟩,⟨(R Z2292 u106 106),Z6540,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,⟨⟨(R Z650 u78 78),(R Z4773 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5715 u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u46 Z2456 46),Z6956,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3540⟩,⟨⟨(R u65 Z843 65),(R (R Z4867 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5842,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,Z7353,Z2716,Z2716⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4294,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1180 u88 88),Z5388,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u46 Z2147 46),Z6310,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3000 57)⟩,⟨⟨Z461,(R Z4586 u106 106),Z461,Z461⟩,⟨(R Z1415 u32 32),Z5552,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2352 46),Z6644,(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R u46 Z668 46),(R Z4791 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u96 Z1633 96),Z5752,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2487,(R Z7056 u88 88),Z2487,Z2487⟩,Z3583⟩,⟨⟨Z917,(R Z4888 u78 78),Z917,Z917⟩,⟨(R u117 Z1911 117),Z5962,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),(R Z7575 u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5228,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R Z6056 u88 88),Z1990,Z1990⟩,⟨(R u120 Z2891 120),Z7784,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u86 Z264 86),Z4366,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1282,Z5447,Z1282,Z1282⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,Z3050⟩,⟨⟨(R u4 Z548 4),Z4666,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z5661,Z1469,Z1469⟩,⟨Z2404,Z6749,Z2404,Z2404⟩,Z3412⟩,⟨⟨(R u79 Z747 79),(R Z4819 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1760 u106 106),(R Z5786 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z7123,Z2585,Z2585⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5283,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2029,Z6142,Z2029,Z2029⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z346 4),Z4414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,Z5481,Z1336,Z1336⟩,⟨Z2267,(R Z6468 u88 88),Z2267,Z2267⟩,Z3105⟩,⟨⟨(R u68 Z587 68),Z4707,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5687,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2436 79),Z6791,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3472⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4851 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1818,Z5818,Z1818,Z1818⟩,⟨Z2666,Z7297,Z2666,Z2666⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4246,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5325,Z1135,Z1135⟩,⟨(R u120 Z2076 120),Z6226,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z402 1),Z4530,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5527,Z1372,Z1372⟩,⟨(R u46 Z2299 46),Z6581,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u46 Z656 46),(R Z4777 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u96 Z1583 96),Z5719,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u64 Z2462 64),(R Z6976 u88 88),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3548⟩,⟨⟨Z859,(R Z4874 u78 78),Z859,Z859⟩,⟨(R u68 Z1859 68),Z5852,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z7439,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4309,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z5396,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R u46 Z2154 46),Z6318,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z490 u106 106),Z4614,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1421 96),Z5561,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u46 Z2356 46),Z6678,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3337⟩,⟨⟨(R u46 Z672 46),(R Z4796 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5759 u106 106),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R Z2502 u110 110),Z7062,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3591⟩,⟨⟨Z941,(R Z4895 u78 78),Z941,Z941⟩,⟨(R u46 Z1929 46),(R Z5984 u88 88),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2817 53),Z7594,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5248 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2002,Z6070,Z2002,Z2002⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),Z7846,(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4382 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1305,Z5453,Z1305,Z1305⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z557 4),Z4674,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,(R Z5665 u106 106),Z1473,Z1473⟩,⟨Z2412,Z6769,Z2412,Z2412⟩,Z3418⟩,⟨⟨(R u79 Z751 79),(R Z4825 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1773,Z5793,Z1773,Z1773⟩,⟨(R Z2608 u118 118),Z7140,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4200,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5291,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z6162,Z2052,Z2052⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z353 4),Z4419,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,Z5489,Z1340,Z1340⟩,⟨Z2275,(R Z6484 u88 88),Z2275,Z2275⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z599,Z4726,Z599,Z599⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5700,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u79 Z2442 79),Z6898,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3493⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4858 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1828 4),Z5827,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2697 120),Z7304,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4254,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,Z5339,Z1151,Z1151⟩,⟨(R u57 Z2089 57),Z6284,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z422 65),(R Z4558 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5534,Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6602,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3259 u128 128)⟩,⟨⟨Z660,(R Z4782 u78 78),Z660,Z660⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5729,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u46 Z2467 46),Z6998,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3566⟩,⟨⟨(R Z887 u22 22),(R Z4878 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1864 68),Z5862,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z7468,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4322,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1245 57),Z5411,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6338,Z2196,Z2196⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z514 u15 15),Z4624,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1427 96),Z5567,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u46 Z2360 46),(R Z6719 u88 88),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3352⟩,⟨⟨(R u79 Z735 79),(R Z4801 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5766 u106 106),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7068,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3606⟩,⟨⟨Z961,(R Z4902 u78 78),Z961,Z961⟩,⟨(R u46 Z1942 46),Z6006,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2821 53),(R Z7640 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5266,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z6092,Z2010,Z2010⟩,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z327 79),Z4392,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1316,(R Z5464 u106 106),Z1316,Z1316⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,Z3094⟩,⟨⟨(R u4 Z564 4),Z4688,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,(R Z5670 u106 106),Z1497,Z1497⟩,⟨(R Z2423 u15 15),Z6777,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3425⟩,⟨⟨(R u79 Z755 79),(R Z4842 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1802,Z5800,Z1802,Z1802⟩,⟨Z2634,Z7191,Z2634,Z2634⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4220,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1119 86),Z5301,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2060,(R Z6186 u88 88),Z2060,Z2060⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z371 68),Z4486,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z5498,Z1347,Z1347⟩,⟨Z2287,Z6508,Z2287,Z2287⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z638 79),(R Z4768 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1564,Z5707,Z1564,Z1564⟩,⟨(R u79 Z2447 79),Z6929,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3503⟩,⟨⟨(R u96 Z804 96),(R (R Z4862 u78 78) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),Z5835,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2705 120),Z7323,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4274 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1176 u88 88),Z5371,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u121 Z2125 121),Z6300,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z436,(R Z4570 u106 106),Z436,Z436⟩,⟨Z1393,(R Z5546 u106 106),Z1393,Z1393⟩,⟨Z2347,Z6620,Z2347,Z2347⟩,(R u64 Z3265 64)⟩,⟨⟨Z664,(R Z4787 u78 78),Z664,Z664⟩,⟨(R u79 Z1593 79),Z5737,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u64 Z2471 64),Z7042,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3575⟩,⟨⟨(R u86 Z901 86),(R Z4883 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1885 53),Z5872,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z7480,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4342,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z5419,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,(R Z6354 u88 88),Z2204,Z2204⟩,(R u121 Z3028 121)⟩,⟨⟨Z523,Z4642,Z523,Z523⟩,⟨(R u96 Z1432 96),Z5576,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2364 46),Z6735,(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3359⟩,⟨⟨(R u79 Z739 79),(R Z4806 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1698 65),(R Z5771 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7072,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3637⟩,⟨⟨Z968,Z5206,Z968,Z968⟩,⟨(R Z1973 u118 118),Z6022,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7700,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z3992 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z5223,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6050,Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z7760,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z228,Z4358,Z228,Z228⟩,⟨(R u121 Z1277 121),Z5429,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z6408,Z2215,Z2215⟩,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z538 79),Z4652,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1447,Z5585,Z1447,Z1447⟩,⟨Z2401,Z6743,Z2401,Z2401⟩,Z3385⟩,⟨⟨(R u79 Z744 79),(R Z4815 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1729,(R Z5778 u106 106),Z1729,Z1729⟩,⟨Z2581,Z7080,Z2581,Z2581⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5276 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2025,Z6132,Z2025,Z2025⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z340 4),Z4402,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,⟨Z2256,(R Z6462 u88 88),Z2256,Z2256⟩,Z3102⟩,⟨⟨(R u68 Z581 68),Z4704,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z5682,Z1507,Z1507⟩,⟨Z2432,Z6784,Z2432,Z2432⟩,Z3469⟩,⟨⟨(R Z780 u15 15),(R Z4848 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1815,Z5815,Z1815,Z1815⟩,⟨Z2662,Z7294,Z2662,Z2662⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4234,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5312,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u120 Z2070 120),Z6214,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z5521,Z1363,Z1363⟩,⟨Z2293,Z6552,Z2293,Z2293⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z653,(R (R Z4774 u78 78) u106 106),Z653,Z653⟩,⟨(R u96 Z1580 96),(R Z5716 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 (R u46 Z2457 46) 64),Z6961,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,Z3543⟩,⟨⟨(R u65 Z845 65),(R Z4868 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5845,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7359,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4302,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,Z5389,Z1181,Z1181⟩,⟨(R u46 Z2148 46),Z6312,(R u46 Z2148 46),(R u46 Z2148 46)⟩,(R u57 Z3001 57)⟩,⟨⟨Z462,(R Z4588 u106 106),Z462,Z462⟩,⟨Z1418,Z5557,Z1418,Z1418⟩,⟨(R u46 Z2353 46),Z6646,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨Z669,(R Z4792 u78 78),Z669,Z669⟩,⟨(R u96 Z1635 96),(R Z5753 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2489,Z7057,Z2489,Z2489⟩,Z3585⟩,⟨⟨Z926,(R Z4891 u78 78),Z926,Z926⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z7580,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5232,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,Z6060,Z1995,Z1995⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z7788,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u86 Z270 86),Z4368,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1288,Z5449,Z1288,Z1288⟩,⟨Z2233,Z6418,Z2233,Z2233⟩,Z3052⟩,⟨⟨(R u4 Z551 4),Z4668,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨Z2406,Z6764,Z2406,Z2406⟩,Z3413⟩,⟨⟨(R u79 Z748 79),(R Z4821 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),(R Z5787 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,Z7125,Z2601,Z2601⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4194,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5284,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6149,Z2030,Z2030⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z347 4),Z4416,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,Z5485,Z1337,Z1337⟩,⟨Z2268,(R Z6470 u88 88),Z2268,Z2268⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z589 68),Z4708,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5691,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u79 Z2437 79),(R Z6826 u88 88),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3488⟩,⟨⟨(R Z784 u32 32),(R Z4852 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1822 4),Z5821,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z7298,Z2668,Z2668⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4248,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,Z5326,Z1137,Z1137⟩,⟨Z2078,Z6234,Z2078,Z2078⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5529,Z1373,Z1373⟩,⟨(R u46 Z2300 46),Z6582,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3237⟩,⟨⟨Z657,(R Z4778 u78 78),Z657,Z657⟩,⟨(R u96 Z1584 96),Z5723,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u64 Z2464 64),(R Z6979 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3550⟩,⟨⟨Z864,(R Z4875 u78 78),Z864,Z864⟩,⟨(R u68 Z1860 68),Z5855,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z7450,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4310,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨Z2160,Z6322,Z2160,Z2160⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4616,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1424,Z5564,Z1424,Z1424⟩,⟨(R u46 Z2357 46),Z6682,(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3339⟩,⟨⟨(R u79 Z732 79),(R Z4797 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5761 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7063,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3593⟩,⟨⟨Z945,(R Z4896 u78 78),Z945,Z945⟩,⟨(R u46 Z1935 46),Z5994,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2818 53),Z7598,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z5250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2003,Z6072,Z2003,Z2003⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z303 u15 15),(R Z4384 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1310,(R Z5454 u106 106),Z1310,Z1310⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z560 4),Z4676,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R Z5666 u106 106),Z1476,Z1476⟩,⟨Z2413,Z6770,Z2413,Z2413⟩,Z3420⟩,⟨⟨(R u79 Z752 79),(R (R Z4839 u78 78) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,Z5794,Z1782,Z1782⟩,⟨(R Z2609 u118 118),Z7142,(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4206,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5292,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2057,Z6174,Z2057,Z2057⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z361 68),Z4420,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2276,(R Z6486 u88 88),Z2276,Z2276⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z609,Z4728,Z609,Z609⟩,⟨(R u96 Z1539 96),Z5701,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2443 79),Z6919,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3495⟩,⟨⟨(R u79 Z793 79),(R (R Z4859 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1831 4),Z5829,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2698 120),Z7305,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4258,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,Z5360,Z1155,Z1155⟩,⟨(R u57 Z2095 57),Z6286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z424 65),(R Z4562 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5540,Z1390,Z1390⟩,⟨(R Z2344 u110 110),Z6606,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u46 Z661 46),(R Z4783 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u96 Z1588 96),Z5730,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u64 (R u46 Z2468 46) 64),Z7006,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,Z3570⟩,⟨⟨(R Z890 u22 22),(R Z4880 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7469,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4330 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),Z5415,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z515 u15 15),Z4626,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1429,Z5570,Z1429,Z1429⟩,⟨(R u46 Z2361 46),Z6728,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3353⟩,⟨⟨(R u79 Z736 79),(R Z4802 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),(R Z5767 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7069,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩,⟨⟨Z964,(R Z4903 u78 78),Z964,Z964⟩,⟨Z1954,Z6010,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z7643 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4028 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5267,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2012,Z6110,Z2012,Z2012⟩,(R u57 Z2928 57)⟩,⟨⟨Z330,Z4394,Z330,Z330⟩,⟨Z1325,(R Z5465 u106 106),Z1325,Z1325⟩,⟨Z2243,(R Z6450 u88 88),Z2243,Z2243⟩,Z3098⟩,⟨⟨(R u4 Z566 4),Z4690,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,(R Z5671 u106 106),Z1498,Z1498⟩,⟨Z2428,Z6780,Z2428,Z2428⟩,Z3427⟩,⟨⟨(R u79 Z756 79),(R Z4843 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1805,Z5801,Z1805,Z1805⟩,⟨Z2635,Z7225,Z2635,Z2635⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4226,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5302,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u120 Z2062 120),(R Z6188 u88 88),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,Z5501,Z1349,Z1349⟩,⟨(R Z2289 u106 106),Z6514,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3158⟩,⟨⟨(R u79 Z639 79),(R Z4769 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1566,(R Z5709 u106 106),Z1566,Z1566⟩,⟨Z2448,Z6933,Z2448,Z2448⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R (R Z4863 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5836,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z7325,Z2706,Z2706⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4286,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1177 u88 88),(R Z5375 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2126 121),(R Z6302 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z440,(R Z4578 u106 106),Z440,Z440⟩,⟨Z1394,(R Z5549 u106 106),Z1394,Z1394⟩,⟨(R u46 Z2349 46),Z6622,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u46 Z665 46),(R Z4788 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u79 Z1595 79),Z5741,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2473 64),Z7050,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3577⟩,⟨⟨(R u86 Z903 86),(R Z4884 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1900 117),Z5954,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z7490,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4344,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z5420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z525 79),Z4644,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 Z1433 96),Z5578,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2365 46),(R Z6736 u88 88),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3373⟩,⟨⟨(R u79 Z740 79),(R Z4810 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1700 65),(R Z5772 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7073,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3641⟩,⟨⟨Z969,Z5207,Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),Z6032,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7705,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3994 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5224,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6052,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7779,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4362,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1279 121),Z5430,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6412,Z2219,Z2219⟩,(R u121 Z3040 121)⟩,⟨⟨Z543,Z4654,Z543,Z543⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨Z2402,Z6745,Z2402,Z2402⟩,Z3386⟩,⟨⟨(R u79 Z745 79),(R (R Z4816 u78 78) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,(R Z5781 u106 106),Z1734,Z1734⟩,⟨Z2582,Z7104,Z2582,Z2582⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5277,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2027,Z6133,Z2027,Z2027⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z341 4),Z4404,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5476,Z1331,Z1331⟩,⟨Z2258,(R Z6464 u88 88),Z2258,Z2258⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z583 68),Z4705,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1510,Z5685,Z1510,Z1510⟩,⟨Z2433,Z6788,Z2433,Z2433⟩,Z3470⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4849 u78 78) u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨Z2663,(R Z7295 u88 88),Z2663,Z2663⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4236,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5315,Z1129,Z1129⟩,⟨(R u120 Z2072 120),Z6222,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z398 1),Z4520,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,Z5523,Z1364,Z1364⟩,⟨(R Z2294 u106 106),Z6570,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,⟨⟨Z654,(R Z4775 u78 78),Z654,Z654⟩,⟨(R u96 Z1581 96),Z5717,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 Z2458 46),Z6968,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),(R Z4869 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5846,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),Z7365,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4306,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5392,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u46 Z2149 46),Z6314,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z487 u78 78),Z4592,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1419 u32 32),Z5558,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2354 46),Z6654,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3331⟩,⟨⟨(R u46 Z670 46),(R Z4793 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u96 Z1638 96),(R Z5754 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z7058,Z2498,Z2498⟩,Z3586⟩,⟨⟨Z935,(R Z4892 u78 78),Z935,Z935⟩,⟨(R u117 Z1917 117),Z5970,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z7586,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u78 78) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5233,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,Z6066,Z1998,Z1998⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z7824,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4374,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1300,Z5451,Z1300,Z1300⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,Z3066⟩,⟨⟨(R u4 Z554 4),Z4670,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R Z5663 u106 106),Z1471,Z1471⟩,⟨Z2407,Z6766,Z2407,Z2407⟩,Z3415⟩,⟨⟨(R u79 Z749 79),(R Z4823 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1764 u106 106),(R Z5788 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z7132,Z2602,Z2602⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4196,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5289,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2031,Z6150,Z2031,Z2031⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z351 4),Z4417,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨Z2273,(R Z6474 u88 88),Z2273,Z2273⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4722,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),Z5692,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2438,Z6845,Z2438,Z2438⟩,Z3489⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4856 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1825 4),Z5822,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),Z7301,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4250,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1139,Z5333,Z1139,Z1139⟩,⟨Z2083,(R Z6246 u88 88),Z2083,Z2083⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z418 65),Z4550,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5530,Z1375,Z1375⟩,⟨Z2321,Z6584,Z2321,Z2321⟩,Z3256⟩,⟨⟨Z658,(R Z4779 u78 78),Z658,Z658⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5724,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u46 Z2465 46),Z6989,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3560⟩,⟨⟨Z879,(R Z4876 u78 78),Z879,Z879⟩,⟨(R u68 Z1862 68),Z5856,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z7458,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4314,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),Z5406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4618,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1425 96),Z5565,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u46 Z2358 46),Z6702,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3341⟩,⟨⟨(R u79 Z733 79),(R Z4798 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z5762 u106 106),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7065,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3594⟩,⟨⟨Z948,(R Z4897 u78 78),Z948,Z948⟩,⟨(R u46 Z1938 46),Z5998,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2819 53),Z7602,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4022 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,Z6076,Z2004,Z2004⟩,(R u57 Z2921 57)⟩,⟨⟨(R u79 Z315 79),Z4388,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1311,Z5457,Z1311,Z1311⟩,⟨Z2240,Z6438,Z2240,Z2240⟩,Z3076⟩,⟨⟨(R u4 Z561 4),Z4682,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R Z5667 u106 106),Z1495,Z1495⟩,⟨Z2415,Z6774,Z2415,Z2415⟩,Z3422⟩,⟨⟨(R u79 Z753 79),(R Z4840 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,Z5795,Z1787,Z1787⟩,⟨(R Z2611 u118 118),Z7164,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3725⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R u86 Z1108 86),Z5296,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2058,Z6182,Z2058,Z2058⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),(R Z4474 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,Z5493,Z1344,Z1344⟩,⟨Z2278,Z6502,Z2278,Z2278⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z621 u15 15),Z4730,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5705,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u79 Z2445 79),(R Z6920 u88 88),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3500⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4860 u78 78) u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1833 4),Z5830,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),(R Z7320 u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4266,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z5361,Z1172,Z1172⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z427 65),(R Z4564 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5543 u106 106),Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z6610,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u46 Z662 46),(R Z4784 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5731,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u46 Z2469 46),Z7028,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3572⟩,⟨⟨(R u86 Z895 86),(R Z4881 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1874 53),Z5867,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z7474,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4336,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1256,Z5416,Z1256,Z1256⟩,⟨Z2200,Z6342,Z2200,Z2200⟩,(R u121 Z3026 121)⟩,⟨⟨Z517,Z4628,Z517,Z517⟩,⟨Z1430,Z5571,Z1430,Z1430⟩,⟨(R u46 Z2362 46),Z6732,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3355⟩,⟨⟨(R u79 Z737 79),(R (R Z4803 u78 78) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1689 65),(R Z5768 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7070 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨Z966,Z5193,Z966,Z966⟩,⟨Z1963,Z6018,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7649 u88 88),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1018 u88 88),(R Z5269 u106 106),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2014,Z6118,Z2014,Z2014⟩,(R u57 Z2929 57)⟩,⟨⟨Z334,Z4396,Z334,Z334⟩,⟨Z1327,(R Z5466 u106 106),Z1327,Z1327⟩,⟨Z2245,(R Z6452 u88 88),Z2245,Z2245⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5673,Z1499,Z1499⟩,⟨Z2429,(R Z6781 u88 88),Z2429,Z2429⟩,Z3428⟩,⟨⟨(R u79 Z757 79),(R Z4844 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z5805,Z1808,Z1808⟩,⟨Z2639,Z7250,Z2639,Z2639⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5305,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u120 Z2064 120),Z6202,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z378 68),Z4502,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1353,Z5506,Z1353,Z1353⟩,⟨(R Z2290 u106 106),Z6524,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 (R u46 Z3170 46) 64)⟩,⟨⟨(R u79 Z640 79),(R Z4770 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1568,(R Z5710 u106 106),Z1568,Z1568⟩,⟨Z2454,(R Z6934 u88 88),Z2454,Z2454⟩,Z3538⟩,⟨⟨(R u1 Z828 1),(R (R Z4865 u78 78) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1838 4),Z5837,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2709 120),(R Z7334 u88 88),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1178 u88 88),(R Z5380 u106 106),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u121 Z2128 121),(R Z6304 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z446,(R Z4582 u106 106),Z446,Z446⟩,⟨Z1397,(R Z5550 u106 106),Z1397,Z1397⟩,⟨(R u46 Z2350 46),Z6634,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u64 Z3270 64)⟩,⟨⟨Z666,(R (R Z4789 u78 78) u106 106),Z666,Z666⟩,⟨(R u79 Z1596 79),Z5750,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u64 Z2474 64),Z7053,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3579⟩,⟨⟨(R u86 Z908 86),(R Z4886 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1903 117),Z5956,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z7509 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4346,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),Z5423,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z6402 u88 88),Z2210,Z2210⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z526 79),Z4646,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1438 96),Z5579,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2366 46),Z6737,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3375⟩,⟨⟨(R u79 Z741 79),(R Z4811 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1706,(R Z5773 u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7076,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩,⟨⟨Z970,Z5215,Z970,Z970⟩,⟨(R (R Z1975 u110 110) u118 118),Z6036,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u117 Z2843 117),Z7724,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3986 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23811 ok23811)
