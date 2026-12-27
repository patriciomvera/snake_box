import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s27695 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424627) (lf 990906273405468704) (lf 90119)) (node (lf 7046766629) (lf 1008901980485435436) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 1117015860944044090) (lf 14430134419) (lf 14430134419)) (node (lf 16175177957) (lf 124807857881120) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 31339772698647) (lf 1144039658134208556) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764505) (lf 1080981565829988430) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712114405) (lf 1044959921408114758) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 981896877879017548) (lf 14161240211) (lf 14161240211)) (node (lf 117111747322053) (lf 5234966580) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523538511) (lf 9150611998930776129622) (lf 8523538511) (lf 8523538511)) (node (lf 139654621692128) (lf 7305649321597894688782) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 516129) (lf 1080981567373705302) (lf 516129) (lf 516129)) (node (lf 100344827885064449117683724) (lf 8265060179407863906358) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755045) (lf 1022424876948422668) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359035) (lf 7969732112650693017622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3441021) (lf 91263223595046) (lf 1597575)) (node (lf 24741897609229) (lf 100060793061420) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 1035940071326990412) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 1022435873675477028) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 8321925125) (lf 1155085) (lf 1155085)) (node (lf 66524279136281) (lf 819750798014988334) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843141784) (lf 1117018059967332430) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 675616914080448524) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615582834835) (lf 1144026464598868044) (lf 100615582834835) (lf 100615582834835)) (node (lf 127008023060679) (lf 136347495546932) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890961617) (lf 1026940570130219098) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260685) (lf 8560172033800502018062) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1026943867054456839) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 8486511180285328752694) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 1022435872199081998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 8560226081394077073430) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 100064484048940) (lf 1044949469739221040) (lf 1613957)) (node (lf 96218677297294) (lf 1035940071326973996) (lf 96218677297294) (lf 96218677297294)) (node (lf 5973401683) (lf 8855401037858544992332) (lf 5973401683) (lf 5973401683)) (node (lf 958515) (lf 124808529051696) (lf 958515) (lf 958515))) (node (node (lf 95667176464518) (lf 1080963975053443126) (lf 95667176464518) (lf 95667176464518)) (node (lf 4228341807) (lf 95665833754670) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605901) (lf 9150566961834990714964) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712130793) (lf 8560172032700990390284) (lf 16712130793) (lf 16712130793))) (node (node (lf 3825475609) (lf 136348502523982) (lf 3825475609) (lf 3825475609)) (node (lf 7047094345) (lf 1035947767908483124) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 9372026976508780085344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359011) (lf 936830091722489876) (lf 3359011) (lf 3359011))) (node (node (lf 88255274414894044227608580) (lf 125352647884805) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 62127843418185) (lf 963882476215304250) (lf 62127843418185) (lf 62127843418185)) (node (lf 892971) (lf 124804636344342) (lf 892971) (lf 892971)) (node (lf 3211609) (lf 8560226083593100328986) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598041) (lf 8926494764) (lf 8560181070686570725444) (lf 598041)) (node (lf 3959857203) (lf 1008923970718318636) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 8855464088253328293964) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056403) (lf 124807857881150) (lf 2056403) (lf 2056403))) (node (node (lf 114358941237388) (lf 125351036928005) (lf 114358941237388) (lf 114358941237388)) (node (lf 14161600707) (lf 1008901982364893230) (lf 14161600707) (lf 14161600707)) (node (lf 6510305367) (lf 9150666041026793046100) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065690716) (lf 7674521152677973508110) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1269901) (lf 1035944471454072916) (lf 1269901) (lf 1269901)) (node (lf 6107521035) (lf 1080990361923141684) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 1144040757646032998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 8117450179329202356244) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360931) (lf 1144046255204073477) (lf 100617059360931) (lf 100617059360931)) (node (lf 1080987069898653896) (lf 981901273039798330) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859787) (lf 124804904976410) (lf 1859787) (lf 1859787)) (node (lf 3359079) (lf 4161208352) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3309943) (lf 90163711967268) (lf 286731)) (node (lf 11342766245) (lf 1144009971319816236) (lf 11342766245) (lf 11342766245)) (node (lf 51133264076883) (lf 125352647884858) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584211047) (lf 120952923586592) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 112159112134708) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 136347764326444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 1008926169741606990) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 1022438075651555408) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 1026932874152804428) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412634141899923931268) (lf 123151745237044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7674593210272011567118) (lf 3482023) (lf 3482023))) (node (node (lf 4228079631) (lf 1144031962157006934) (lf 4228079631) (lf 4228079631)) (node (lf 121510062301387) (lf 1008906378532208694) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642341) (lf 1022438071088152588) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 82467130572822) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7674728331454972461094) (lf 1335443)) (node (lf 11068532857727317475340) (lf 100063880069164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237781) (lf 1144026463994495052) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 124805710282790) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 139646432870407) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11511308765289750265880) (lf 1080959575597203502) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 1117024657037197390) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 76969974956044) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 117656804573262) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486466154191170060422) (lf 1008922871206674484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709823844560) (lf 9372026973210245202010) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244303) (lf 7969930266636251168782) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 1080987064797626464) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 9371954895824997842998) (lf 5436465223) (lf 5436465223)) (node (lf 132506789388457) (lf 1022401787740766228) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 972862187813208090) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 8926117932) (lf 972885277557686328) (lf 319495)) (node (lf 1071952929991475342) (lf 1144026463994478636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401623) (lf 8265123241897275113548) (lf 5973401623) (lf 5973401623)) (node (lf 811091) (lf 127558583386160) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 1144014369836744758) (lf 2214731791) (lf 2214731791)) (node (lf 69823216672815) (lf 8855392014166615818286) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556749) (lf 8486511196778003169364) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114393) (lf 8117540246923703418892) (lf 16712114393) (lf 16712114393))) (node (node (lf 14563877015) (lf 139646903238734) (lf 14563877015) (lf 14563877015)) (node (lf 14564270279) (lf 1144034160575987764) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 9150621013826612281444) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260709) (lf 7969732111551181389844) (lf 3260709) (lf 3260709))) (node (node (lf 1026913085091496068) (lf 1144039658738401380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192721) (lf 1080976068271767610) (lf 62128917192721) (lf 62128917192721)) (node (lf 811051) (lf 124804636540950) (lf 811051) (lf 811051)) (node (lf 3359067) (lf 1044925280483049504) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 95666437521454) (lf 8117504250012521594950) (lf 1253511)) (node (lf 12282388643) (lf 1144031961552699436) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 9150621000632472748108) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056518695862450) (lf 124809065988158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 8321974277) (lf 3422724115) (lf 3422724115)) (node (lf 55530505150531) (lf 1035923580129165358) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510272591) (lf 9372062998708729348180) (lf 6510272591) (lf 6510272591)) (node (lf 14093884496544902529086) (lf 693632410088325134) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1810581) (lf 1117009264881107028) (lf 1810581) (lf 1810581)) (node (lf 13758980235) (lf 1117024657037197364) (lf 13758980235) (lf 13758980235)) (node (lf 108203214755541699262988326) (lf 1144050653250683000) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375413) (lf 693636809208578070) (lf 3375413) (lf 3375413))) (node (node (lf 6715398561535624495238) (lf 136348368339064) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1080987069898621072) (lf 1008923970718318650) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1663147) (lf 1022431474957811738) (lf 1663147) (lf 1663147)) (node (lf 3309929) (lf 108856349278240) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 936838887815708708) (lf 548899)) (node (lf 1400875) (lf 116553870114860) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 136347764326458) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735143) (lf 1022408385884373028) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 117656670355508) (lf 9597722763) (lf 9597722763)) (node (lf 100617260679318) (lf 954858784151732270) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709622493337) (lf 119855089664078) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147447) (lf 1044959922616074328) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645284720644) (lf 1080976069681348684) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1630279) (lf 981896874993221684) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1117010363654537302) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 891790796243009550) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 1080983766262743130) (lf 188431) (lf 188431)) (node (lf 114912724033677) (lf 8265105215404137693238) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738601) (lf 124804099473422) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490115) (lf 1044917583901818902) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1089541) (lf 3539327) (lf 127550328602672) (lf 1089541)) (node (lf 34637904994343) (lf 123151745237036) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 8412670172889455689804) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 1022435873809694758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758505101) (lf 954863185486839862) (lf 13758505101) (lf 13758505101)) (node (lf 11585104751532957909034) (lf 7896125293534955274286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 1144050653250650190) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577650871) (lf 1044912086343483404) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 123154362794062) (lf 1253401) (lf 1253401)) (node (lf 4899528773) (lf 1144030862041055284) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 8486529217773582450784) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 675621312126959636) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1144037459580928096) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 9150620988537844842550) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 124804502323220) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260753) (lf 84666153828378) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 123154228576300) (lf 990906273405468728) (lf 1368199)) (node (lf 62125695672361) (lf 136347495546924) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 981896877275037772) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 124807857881144) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 8926117946) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 8265123225404600696878) (lf 4765294659) (lf 4765294659)) (node (lf 121510733455565) (lf 8486529211176512684116) (lf 121510733455565) (lf 121510733455565)) (node (lf 1040507) (lf 666610813397794830) (lf 1040507) (lf 1040507))) (node (node (lf 50031738707987) (lf 963886877550231636) (lf 50031738707987) (lf 50031738707987)) (node (lf 15638012101) (lf 1117015860944044084) (lf 15638012101) (lf 15638012101)) (node (lf 134705543946405) (lf 9372026978707803340900) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227943) (lf 1044916484390125588) (lf 3227943) (lf 3227943))) (node (node (lf 56628540203047) (lf 126452763689062) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553901350691461298487312) (lf 117653516173370) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 936839987327189024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253509) (lf 954858787440328750) (lf 1253509) (lf 1253509)) (node (lf 64324987297813) (lf 119855089664044) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865689) (lf 9372062994310682837068) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 1022425980218163268) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 112155421147141) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 1144009971320455214) (lf 55531042086981) (lf 55531042086981)) (node (lf 794703) (lf 981902374833176662) (lf 794703) (lf 794703)) (node (lf 2089209) (lf 78068547059726) (lf 2089209) (lf 2089209))) (node (node (lf 2214813711) (lf 1144030862041055239) (lf 2214813711) (lf 2214813711)) (node (lf 51132727140427) (lf 139646433460276) (lf 51132727140427) (lf 51132727140427)) (node (lf 128108608413863) (lf 1022399588180606988) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 82466593570838) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 1144050653854679160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 1144031961552699450) (lf 6107603027) (lf 6107603027)) (node (lf 7584194637) (lf 124805575901216) (lf 7584194637) (lf 7584194637)) (node (lf 3285391) (lf 127550328651808) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969930278730879074340) (lf 1597573)) (node (lf 3959775267) (lf 125351036878892) (lf 3959775267) (lf 3959775267)) (node (lf 102762974726248130400632852) (lf 963882476215320652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735087) (lf 1022424878559035428) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 125353251864628) (lf 13624270987) (lf 13624270987)) (node (lf 135252212498582) (lf 1116988373152989230) (lf 135252212498582) (lf 135252212498582)) (node (lf 9150593986187843240136) (lf 1117015860944044110) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 7986798679) (lf 7674485122781442850828) (lf 7986798679) (lf 7986798679))) (node (node (lf 954846693886673028) (lf 112159112527948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 98531217785703672605851654) (lf 117653516173364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800609) (lf 8855446081551400173658) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 972855590743687182) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 1144034161046044762) (lf 6509830161) (lf 6509830161)) (node (lf 121509793800333) (lf 8265123229802647207990) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205353373736) (lf 1022424877082640398) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 7305793441184017317910) (lf 3342661) (lf 3342661)))) (node (node (node (lf 565253) (lf 119855693643783) (lf 990899676335603760) (lf 565253)) (node (lf 91277957943850287122169894) (lf 963882476215304236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 954875279510765644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 15234220080) (lf 16175145169) (lf 16175145169))) (node (node (lf 81605370723237347941498886) (lf 1008906381015384118) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94905178124557991190806554) (lf 1008901980485697582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817037) (lf 8265123246295321624660) (lf 53332555817037) (lf 53332555817037)) (node (lf 66527500640313) (lf 882782497342423052) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 131950321729614) (lf 5972893719) (lf 5972893719)) (node (lf 5436416069) (lf 1080981565829988404) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 9150621011627589025888) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 81367081943060) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 1080989263820882020) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412365) (lf 1116992771468492854) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052578913616040) (lf 1022431474555158548) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424597) (lf 936833390257569818) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598021) (lf 131950321729580) (lf 936857579513495614) (lf 598021)) (node (lf 11216124826914795094032) (lf 1008922871206674476) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270019068102) (lf 9150593979034708475980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023651) (lf 120952923586616) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 116557292929082) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 8412724199592309817390) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 9371972926716181774420) (lf 15101305045) (lf 15101305045)) (node (lf 2056411) (lf 6051207674188580175886) (lf 2056411) (lf 2056411))) (node (node (lf 119857170497674) (lf 1008922871206674439) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663051) (lf 1080989262411497524) (lf 1663051) (lf 1663051)) (node (lf 9003056068993060733092) (lf 1080990362728530022) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440941) (lf 1044916484390191124) (lf 3440941) (lf 3440941))) (node (node (lf 88859811120685952419553286) (lf 1144040757645852679) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353741) (lf 131948912164922) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958115) (lf 124804904779802) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 114354578391072) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384593) (lf 1026916381478387758) (lf 1384593) (lf 1384593)) (node (lf 1499191) (lf 1080987063388209196) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 1117009263874179150) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566517) (lf 1044959921273897028) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 954875280114745420) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 981884780365135924) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 745559) (lf 1008923972597448790) (lf 745559) (lf 745559)) (node (lf 16712081633) (lf 972855590743441422) (lf 16712081633) (lf 16712081633))) (node (node (lf 4228128791) (lf 1008923973335646294) (lf 4228128791) (lf 4228128791)) (node (lf 44535388872717) (lf 1144014369366425654) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076843046387410583718) (lf 1022408384273760268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211577) (lf 972859988789952534) (lf 3211577) (lf 3211577))) (node (node (lf 3825541159) (lf 139647037456508) (lf 3825541159) (lf 3825541159)) (node (lf 14698586323) (lf 1144034160575987770) (lf 14698586323) (lf 14698586323)) (node (lf 7315693613) (lf 15234170912) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 1044942872669356064) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 1044949469739221024) (lf 155655)) (node (lf 3825606697) (lf 1035923578652311596) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 123153624596538) (lf 14698569923) (lf 14698569923)) (node (lf 16175177933) (lf 124808529051680) (lf 16175177933) (lf 16175177933))) (node (node (lf 7379454317793767374980) (lf 100064484048948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34638307581975) (lf 126452159529004) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 1117010363385823310) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114389) (lf 972891875365814352) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 1008918475643289676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 116553870164020) (lf 125907840344261) (lf 125907840344261)) (node (lf 712783) (lf 1026938371106963542) (lf 712783) (lf 712783)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371))) (node (node (lf 1812127759) (lf 1117010364258517078) (lf 1812127759) (lf 1812127759)) (node (lf 100344827939109294114947084) (lf 9371864823832450269238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273498697) (lf 1022425976460066828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391803) (lf 8117306065240637866006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3473789) (lf 891803990382477350) (lf 1204363)) (node (lf 26941055082509) (lf 963870381587218476) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 1080976068271784012) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040911023) (lf 1022438072698765348) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 8926494772) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279119913) (lf 9371765740242601426990) (lf 66524279119913) (lf 66524279119913)) (node (lf 9150593986187708924056) (lf 1144039658134208590) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130775) (lf 7305586270103599759372) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 116557158711374) (lf 118209782161559) (lf 118209782161559)) (node (lf 127008023044291) (lf 8322138164) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101305049) (lf 9371972930014716657754) (lf 15101305049) (lf 15101305049)) (node (lf 3293453) (lf 7969885230639977381902) (lf 3293453) (lf 3293453))) (node (node (lf 87650737709102135901454371) (lf 1026943869403299936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8707854107422429315212) (lf 8855446061760190873654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404841) (lf 1022438071222370318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342667) (lf 84665616826394) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 3892674565) (lf 114354578505784) (lf 1105927)) (node (lf 130853629149350) (lf 1080976068271767596) (lf 130853629149350) (lf 130853629149350)) (node (lf 48934106587159) (lf 9150548943038434689100) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 114357464334384) (lf 974947) (lf 974947))) (node (node (lf 95667109314694) (lf 1116992772072472630) (lf 95667109314694) (lf 95667109314694)) (node (lf 69823216705583) (lf 1144009971320078382) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555767885) (lf 981901275321548884) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712130777) (lf 7969930265536739541004) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972959257) (lf 8322138117) (lf 5972959257) (lf 5972959257)) (node (lf 7047159881) (lf 1080983764853276724) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 1117015861212676192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 972858889278324756) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130211) (lf 125353252061284) (lf 125905424130211) (lf 125905424130211)) (node (lf 62128917192781) (lf 981896874993221690) (lf 62128917192781) (lf 62128917192781)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411)) (node (lf 3227993) (lf 90164114522144) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598057) (lf 139646432804869) (lf 8117504248913009967172) (lf 598057)) (node (lf 3557187619) (lf 1035945568885194796) (lf 3557187619) (lf 3557187619)) (node (lf 1108003719927611542) (lf 9150611993433217990732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 114355853721662) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 125353251864634) (lf 1204243) (lf 1204243)) (node (lf 8338874188302428700867) (lf 9371954891426951331886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510305359) (lf 1080980467123880020) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347548) (lf 7969669057857863204878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832328845) (lf 1035944471588290644) (lf 14832328845) (lf 14832328845)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118798918) (lf 1117024657305698416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 8117504222524730900500) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229187940496) (lf 1008922871206674490) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859755) (lf 124804905025562) (lf 1859755) (lf 1859755)) (node (lf 3408231) (lf 114354578456608) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 936838887815643172) (lf 548875)) (node (lf 15637749927) (lf 100059182432300) (lf 15637749927) (lf 15637749927)) (node (lf 48933972369477) (lf 1144039658134208570) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523751535) (lf 124809334456352) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885787659) (lf 8926117940) (lf 2885787659) (lf 2885787659)) (node (lf 93696104703966975552176150) (lf 1144050653250650156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043033) (lf 1035947767908483150) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523817079) (lf 1044959922079203408) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836929063844724740) (lf 1026932871938015239) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8412670170696942895236) (lf 139646432919604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321753) (lf 9371981935014948159574) (lf 6510321753) (lf 6510321753)) (node (lf 3514795) (lf 78069486714894) (lf 3514795) (lf 3514795))) (node (node (lf 221199) (lf 1008926172224684122) (lf 221199) (lf 221199)) (node (lf 114912724082829) (lf 1080963973643878454) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227529) (lf 1044959917515800588) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522875) (lf 82467533226006) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3408255) (lf 8560181054193896308774) (lf 1597587)) (node (lf 1433647) (lf 1144014369366392876) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913489) (lf 124805710331942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 100064484081718) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511308765289616048152) (lf 95665833590830) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820241098) (lf 131949717749838) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114783927) (lf 882782497342226444) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 119855693643854) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035945575462789254) (lf 1080980466318344244) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859683) (lf 1117012562677792858) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 8117504219226196017166) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 1117015861816655968) (lf 11476983971) (lf 11476983971)) (node (lf 44535523106831) (lf 9150611981338590085174) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 124804502126612) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457359) (lf 1044919782924877850) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 116557158711340) (lf 990899676335603768) (lf 581639)) (node (lf 62125695688749) (lf 119852807864364) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 8412697194487219961932) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 15234220088) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1144014369366392839) (lf 3288473615) (lf 3288473615)) (node (lf 8523341879) (lf 954858786836348974) (lf 8523341879) (lf 8523341879)) (node (lf 123709890978005) (lf 8855446078252865290324) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712016089) (lf 8560262104693537964044) (lf 16712016089) (lf 16712016089))) (node (node (lf 14563877013) (lf 139646433083399) (lf 14563877013) (lf 14563877013)) (node (lf 15638012103) (lf 1026943867054456884) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 1035953266943115364) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 8117306064141126238228) (lf 3309861) (lf 3309861))) (node (node (lf 125355399856260) (lf 1080990363466727526) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553901350691461298487368) (lf 112158508154938) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 614443) (lf 1022424877619511318) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 91262686642208) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 95666437570606) (lf 8560226107782356140102) (lf 1384583)) (node (lf 12282388627) (lf 1008926169741606956) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 9150666036628746534988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 120952923586622) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 8926494778) (lf 5570207763) (lf 5570207763)) (node (lf 55531042021443) (lf 9372026949020989390894) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523620439) (lf 1144030862041382996) (lf 8523620439) (lf 8523620439)) (node (lf 17114783983) (lf 693632412101591054) (lf 17114783983) (lf 17114783983))) (node (node (lf 1810573) (lf 116556554731525) (lf 1810573) (lf 1810573)) (node (lf 14698504387) (lf 1144046255204073524) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 15234719776) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 693636810148102166) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 1144050653250650117) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8855446076609772716176) (lf 1080981565829988410) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9224444023323630321834) (lf 1022435873004388378) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359083) (lf 114354578505760) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 1044925280483213348) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 117653515960364) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 1144050653250650170) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 124805575999524) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 119855693643828) (lf 10403029131) (lf 10403029131)) (node (lf 135252212596902) (lf 963865983540690990) (lf 135252212596902) (lf 135252212596902)) (node (lf 136903762026649) (lf 1144034160575987790) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523800679) (lf 1044959922884509788) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 1117004866700378188) (lf 117108257235091) (lf 117108257235091)) (node (lf 56630151028807) (lf 1008918473160097844) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510288929) (lf 9372062999808240975958) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 1044913185855307790) (lf 3227913) (lf 3227913))) (node (node (lf 516119) (lf 1117012563281772634) (lf 516119) (lf 516119)) (node (lf 130306960662733) (lf 8412679167994082541622) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642313) (lf 1022407284896333838) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 882787994900611094) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 95666437472263) (lf 114354578505776) (lf 106501)) (node (lf 26941189316623) (lf 136347495383084) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 8486457149184428113996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992432) (lf 1022438072832983078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918813498284261508) (lf 954863185621057590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104751532957909018) (lf 8043699246124900122670) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126020317460381850) (lf 139646433460302) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9372063017957162926262) (lf 882782497342357516) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1677910037) (lf 125353251864654) (lf 1677910037) (lf 1677910037)) (node (lf 5436416071) (lf 981902372551442484) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 1026943868665102432) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 7674521155976508391444) (lf 3293461) (lf 3293461))) (node (node (lf 29140078370853) (lf 1144037459110920199) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302181903) (lf 1035927978175676470) (lf 5302181903) (lf 5302181903)) (node (lf 8855486620552901755048) (lf 124804502372372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293521) (lf 84666556481562) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1630343) (lf 123151745122311) (lf 1044949469739221048) (lf 1630343)) (node (lf 62125695672337) (lf 8322138156) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 9371927886321861476428) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 124808529051704) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 9060335674) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 9150566940944269787182) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 8855464092651374805076) (lf 14832853205) (lf 14832853205)) (node (lf 1007707) (lf 666610814337318926) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707979) (lf 981901276059746388) (lf 50031738707979) (lf 50031738707979)) (node (lf 14564335817) (lf 123153624596532) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229124) (lf 1117018060235931748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 882786895388934164) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 126452159528967) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553901350691461298454544) (lf 119852807864378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056429) (lf 990874388038123542) (lf 2056429) (lf 2056429)) (node (lf 3490145) (lf 3758489632) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384581) (lf 963865986695086126) (lf 1384581) (lf 1384581)) (node (lf 11363716797751741530148) (lf 1144034160575987756) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769417) (lf 1144026463994871884) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131061) (lf 1022431477776384068) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 112159112151116) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 100060793061428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040481) (lf 9371927891819419615318) (lf 1040481) (lf 1040481)) (node (lf 17114734817) (lf 78069083930638) (lf 17114734817) (lf 17114734817))) (node (node (lf 4228128795) (lf 1144030862645379156) (lf 4228128795) (lf 4228128795)) (node (lf 44535388921869) (lf 100060793094198) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394310) (lf 1022401787203895308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 82467130441750) (lf 3408183) (lf 3408183))) (node (node (lf 1384489) (lf 139646433460229) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1008926169741606970) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 124805710135328) (lf 7584194605) (lf 7584194605)) (node (lf 3375473) (lf 936856480001851424) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8117504231320823922724) (lf 1138823)) (node (lf 11745452195) (lf 136347495333932) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726246480931749908) (lf 981896874993238092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449731119) (lf 1022425978070679588) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 126452763508788) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 1144009971319865390) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8265118743802991411352) (lf 123153624596558) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1144026463994478597) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 119852807864372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555735073) (lf 9150593986731289870426) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 990869989521604622) (lf 3178765) (lf 3178765))) (node (node (lf 1297089471455625232) (lf 1144034160575987719) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707854109071898132676) (lf 9150566945342316298294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404901) (lf 1022425976594284558) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 8117459187627968741398) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 9060712453) (lf 936857579513495600) (lf 1155205)) (node (lf 91277957943850287122169870) (lf 981896874993221676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 9371900864724097204300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 124807723647024) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96216999387275) (lf 1008906378532012039) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638576148527) (lf 1035923578652573742) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057755) (lf 8412697198885266473044) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164312) (lf 936825693676224524) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 131950455947342) (lf 2214797333) (lf 2214797333)) (node (lf 5973286981) (lf 117656066375732) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1035951067919859808) (lf 1859747) (lf 1859747)) (node (lf 3211553) (lf 81367618813972) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 1080989263955099748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843434573) (lf 9372062982216054931510) (lf 62127843434573) (lf 62127843434573)) (node (lf 909421) (lf 1022435872601735188) (lf 909421) (lf 909421)) (node (lf 3473749) (lf 936833390257618970) (lf 3473749) (lf 3473749)))) (node (node (node (lf 335889) (lf 131948911886343) (lf 972891874627551294) (lf 335889)) (node (lf 11216124826914660876304) (lf 116556554731564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 1008918475039309900) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023635) (lf 124809334456376) (lf 2023635) (lf 2023635))) (node (node (lf 9731956877) (lf 117656670355514) (lf 9731956877) (lf 9731956877)) (node (lf 13624713411) (lf 8486511175887282241582) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 8855473099850629562452) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 675618012652552206) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403094669) (lf 1008922873824018516) (lf 10403094669) (lf 10403094669)) (node (lf 5302231115) (lf 1117018059967332404) (lf 5302231115) (lf 5302231115)) (node (lf 9003074083391570215076) (lf 9372026979807314968678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 936830091722735636) (lf 3457325) (lf 3457325))) (node (node (lf 100616656707747) (lf 1144040758250029158) (lf 100616656707747) (lf 100616656707747)) (node (lf 123709085556881) (lf 136347495546938) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056431) (lf 137999044313114) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 118753161773088) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646737) (lf 1080959577006932014) (lf 1646737) (lf 1646737)) (node (lf 34638441930791) (lf 1117015860944044076) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509781) (lf 1144030862041055310) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852564565) (lf 1022431477910601798) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 954875276826345479) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 1008906378532012084) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523571279) (lf 9371954913417183887446) (lf 8523571279) (lf 8523571279)) (node (lf 2040049) (lf 990869989521358862) (lf 2040049) (lf 2040049))) (node (node (lf 270359) (lf 1026938371710943318) (lf 270359) (lf 270359)) (node (lf 51132727140365) (lf 918834384776822838) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870067985174806694) (lf 124803965386764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227961) (lf 990874387567869974) (lf 3227961) (lf 3227961))) (node (node (lf 7046766631) (lf 95661001654316) (lf 7046766631) (lf 7046766631)) (node (lf 14295916739) (lf 1026943867054456890) (lf 14295916739) (lf 14295916739)) (node (lf 8389501005) (lf 15234220064) (lf 8389501005) (lf 8389501005)) (node (lf 3482023) (lf 936857579513495584) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3539315) (lf 990910671452045344) (lf 548871)) (node (lf 7046832169) (lf 1116988373152940076) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 1144037459110920250) (lf 14698569875) (lf 14698569875)) (node (lf 15906676941) (lf 138002668584992) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 3892740101) (lf 1138699) (lf 1138699)) (node (lf 65425170161703) (lf 1144040757645852716) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930391) (lf 117656066375758) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443547861) (lf 1022435876628267088) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 1008918473160097799) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 117653516009524) (lf 125908377247941) (lf 125908377247941)) (node (lf 1040471) (lf 9371972927815693402198) (lf 1040471) (lf 1040471)) (node (lf 3227907) (lf 8560027918612425900046) (lf 3227907) (lf 3227907))) (node (node (lf 4228079639) (lf 117656670666838) (lf 4228079639) (lf 4228079639)) (node (lf 100344827939107644646129676) (lf 954863182198456374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642343) (lf 1022431474018287628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 8560027923010472411158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1044926379994775590) (lf 1335435)) (node (lf 11068532859376786292772) (lf 981884780365135916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510599237829) (lf 1117004865827618892) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718383) (lf 1044959919126413348) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887652990688889487364) (lf 139646432870405) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279119897) (lf 95662746583086) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 126452159529038) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 7674539165976971395084) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 116557292929102) (lf 118209782145171) (lf 118209782145171)) (node (lf 963880284776317062) (lf 139646433083444) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305041) (lf 1035947769384976474) (lf 15101305041) (lf 15101305041)) (node (lf 3326221) (lf 8117459183229922230286) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1035951068523839584) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 9150593966940080570422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915945) (lf 1044959917650018318) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391821) (lf 84666556350490) (lf 3391821) (lf 3391821)))) (node (node (node (lf 122887) (lf 8925954092) (lf 120952453578808) (lf 122887)) (node (lf 130853629149326) (lf 1117004865827602476) (lf 130853629149326) (lf 130853629149326)) (node (lf 5973401671) (lf 963882478765523020) (lf 5973401671) (lf 5973401671)) (node (lf 974931) (lf 124809065988144) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 100064484622390) (lf 1187857) (lf 1187857)) (node (lf 8523341883) (lf 8043735274921919152174) (lf 8523341883) (lf 8523341883)) (node (lf 68725987057749) (lf 9371927890719907987540) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775456473) (lf 8117504218126684389388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5973155865) (lf 8926494798) (lf 5973155865) (lf 5973155865)) (node (lf 13490512069) (lf 1117012562409111604) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 9372063005305799114848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 990873288056242196) (lf 3195173) (lf 3195173))) (node (node (lf 92370051022980) (lf 125353386279012) (lf 92370051022980) (lf 92370051022980)) (node (lf 53331750395921) (lf 1008918473160097850) (lf 53331750395921) (lf 53331750395921)) (node (lf 909355) (lf 1022408384944848918) (lf 909355) (lf 909355)) (node (lf 3277145) (lf 936838887815544864) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 139646903238700) (lf 8560226106682844512324) (lf 79791760605869320014184452)) (node (lf 3959873587) (lf 1117010363385823276) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1026932873548824652) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 124808529051710) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 131950321729594) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1026916380874407982) (lf 1613893) (lf 1613893)) (node (lf 8523620443) (lf 9372026969911710318676) (lf 8523620443) (lf 8523620443)) (node (lf 1711436585663037532) (lf 8117243010447808053262) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1810587) (lf 1080980467727859796) (lf 1810587) (lf 1810587)) (node (lf 13758980291) (lf 126452159529012) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 9372063014101892137072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 8560226080294565445652) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298467) (lf 1144046255204073479) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080978823225868432) (lf 1080980466318344250) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056395) (lf 137999044558874) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 127550328602656) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 1044925280483147812) (lf 286739)) (node (lf 15637749925) (lf 3892740140) (lf 15637749925) (lf 15637749925)) (node (lf 48933972369429) (lf 1144040757645852730) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211023) (lf 127558583386144) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 9060335668) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730988573316399126) (lf 139646433460268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493385) (lf 1080983764853276750) (lf 123709622493385) (lf 123709622493385)) (node (lf 8121147495) (lf 990910671921840216) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 1026932874287022156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412670172895966150788) (lf 112155421147188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321745) (lf 9150666042126304673878) (lf 6510321745) (lf 6510321745)) (node (lf 3383707) (lf 936826793187737614) (lf 3383707) (lf 3383707))) (node (node (lf 516123) (lf 1008926172358901850) (lf 516123) (lf 516123)) (node (lf 121510062301381) (lf 8043735279319965663286) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 1022398488803180558) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 936831191234314262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3441023) (lf 4161208368) (lf 1597603)) (node (lf 26941189349415) (lf 5234966572) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307415701) (lf 8043735291414593568844) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 1022424878693253158) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797121270329483268) (lf 918834388467810358) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576050203) (lf 1144009971319914542) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020867820241050) (lf 1144046255204073550) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16577781975) (lf 936825693675978764) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198214) (lf 119855827861582) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1035945575395639430) (lf 1117009263874179124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827491) (lf 9372063002007264231514) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 675621310113693716) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 123154228805728) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 1026920778920919094) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899561) (lf 1022407285298987028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211601) (lf 7674584209669826576410) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 117656670355500) (lf 936857579513495608) (lf 1171591)) (node (lf 62125695688745) (lf 123151745400876) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839052823) (lf 8855419052257054507084) (lf 5839052823) (lf 5839052823)) (node (lf 679987) (lf 107758783856696) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 112155286781957) (lf 5435957263) (lf 5435957263)) (node (lf 8523341871) (lf 9371900848231422787630) (lf 8523341871) (lf 8523341871)) (node (lf 123709890977997) (lf 9150593983432754987092) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933528) (lf 5534689832924518449166) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 139647037456462) (lf 1269787) (lf 1269787)) (node (lf 14027399365) (lf 1035951066443415604) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 9371981942711529554020) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 81367618945044) (lf 3162407) (lf 3162407))) (node (node (lf 125355601207428) (lf 1117019159478976517) (lf 125355601207428) (lf 125355601207428)) (node (lf 101553310987325458780586000) (lf 1144026463994478650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490139) (lf 91263626166304) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646727) (lf 918829990421299246) (lf 8117540278809540624454) (lf 1646727)) (node (lf 100067571941522) (lf 1080983764853276716) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769429) (lf 1080976069077368908) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 127558583386174) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 139646903238714) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 1116988373421981742) (lf 55530505183301) (lf 55530505183301)) (node (lf 794711) (lf 8265123247394833252438) (lf 794711) (lf 794711)) (node (lf 140204511772910) (lf 7969687072256372719630) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 120956615032972) (lf 116557159039060) (lf 120956615032972) (lf 120956615032972)) (node (lf 14698504331) (lf 136347764326452) (lf 14698504331) (lf 14698504331)) (node (lf 131407277777095) (lf 1022395190134030348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 7674539171474529533974) (lf 3473717) (lf 3473717))) (node (node (lf 8486322021408760414342) (lf 1144050653720461432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1117010363385823290) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 1022438072027676698) (lf 7584194661) (lf 7584194661)) (node (lf 3391851) (lf 118753161887776) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 990882084149510180) (lf 1138821)) (node (lf 3959791659) (lf 119852807651372) (lf 3959791659) (lf 3959791659)) (node (lf 51132995510293) (lf 139646433460282) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927727) (lf 124805576065060) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 123154228576308) (lf 10403045515) (lf 10403045515)) (node (lf 135252212596886) (lf 1008901980485484590) (lf 135252212596886) (lf 135252212596886)) (node (lf 136904298930377) (lf 1035951066443415630) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800663) (lf 639588115048153100) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 1117004866834595916) (lf 14295408787) (lf 14295408787)) (node (lf 56630687948871) (lf 112158508154932) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510223393) (lf 1144031961553010774) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 882783596854099982) (lf 3260681) (lf 3260681))) (node (node (lf 516111) (lf 119855693922394) (lf 516111) (lf 516111)) (node (lf 121510062301325) (lf 963870384137617462) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 124804099604494) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 936831191234363414) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 100064484048903) (lf 127550328651824) (lf 172037)) (node (lf 34637904994319) (lf 139646432919596) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117540287063797563540) (lf 8855392030659290234956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 1044959919260631078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 963870384741597238) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957843482) (lf 8265060175009817395246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 8043744303011894837332) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 936825693676109836) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 126452763508814) (lf 2214797335) (lf 2214797335)) (node (lf 5973286983) (lf 1008923970718318644) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 9371972933313251541088) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 693635709696950292) (lf 3326229) (lf 3326229))) (node (node (lf 55528357437477) (lf 1144037459715145824) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364581849158054887438) (lf 9371981917422762115126) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150634525732254580904) (lf 1022424877485293588) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342673) (lf 936833390257504282) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335879) (lf 123154362794028) (lf 990910671452045368) (lf 335879)) (node (lf 11215841098488869093392) (lf 139646433083436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 8412724216084984234060) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 118753900298296) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 116553870163973) (lf 3288604689) (lf 3288604689)) (node (lf 5570617411) (lf 981880384600621102) (lf 5570617411) (lf 5570617411)) (node (lf 14832853197) (lf 9150611997831264501844) (lf 14832853197) (lf 14832853197)) (node (lf 1007675) (lf 5682272792713718054926) (lf 1007675) (lf 1007675))) (node (node (lf 14698111123) (lf 1008922871206674437) (lf 14698111123) (lf 14698111123)) (node (lf 15638077641) (lf 1144037459110920244) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229092) (lf 9372063007504822370404) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326247) (lf 972858889278521364) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 1144040757645852677) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461164236816) (lf 123151745400890) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941707) (lf 1022438071759241238) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 4161142816) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 981880385204600878) (lf 1646725) (lf 1646725)) (node (lf 11363716797751741530132) (lf 1026943867054456876) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103971162662587912732344344) (lf 981901273039798350) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566565) (lf 1022435875822960708) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 112155421147143) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 954863182198259764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6107619407) (lf 8486511197877514797142) (lf 6107619407) (lf 6107619407)) (node (lf 2089201) (lf 78069486583822) (lf 2089201) (lf 2089201))) (node (node (lf 270363) (lf 981902375437156438) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 1008906378532044854) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 124803965255692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 82467533094934) (lf 3424567) (lf 3424567))) (node (node (lf 2751782949) (lf 139646903238780) (lf 2751782949) (lf 2751782949)) (node (lf 102157552558725185994768402) (lf 1117012562409111610) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389501029) (lf 15234105376) (lf 8389501029) (lf 8389501029)) (node (lf 3408241) (lf 972885277557686304) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 8560226089090658467876) (lf 1204359)) (node (lf 11745452171) (lf 8321925164) (lf 11745452171) (lf 11745452171)) (node (lf 121510599237843) (lf 1008918473160114252) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194343) (lf 936838889090973732) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 131950321729588) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813353) (lf 819750793585803310) (lf 31339772813353) (lf 31339772813353)) (node (lf 9150593986187843240088) (lf 1144037459110920270) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 7986667575) (lf 6051207673089068548108) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 1144026464464650316) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821735768226848774) (lf 123151745400884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332287299617) (lf 1008926171620704346) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 1044913185855356942) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1144034161180262490) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 981884782647132214) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 936826794463068174) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 7969930271034297679894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 95666437472300) (lf 972891874627551280) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 1008918473160097836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002018649834291348) (lf 8265105227498765598796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974965) (lf 124807857881136) (lf 974965) (lf 974965))) (node (node (lf 783705509597364358) (lf 1026920779524898870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4228341815) (lf 1080959575597367342) (lf 4228341815) (lf 4228341815)) (node (lf 51133398294605) (lf 8486484175180238897236) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872496543863466164280) (lf 7969876222341210996748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 136347495546885) (lf 3825410069) (lf 3825410069)) (node (lf 7047028805) (lf 1144031961552699444) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 9371981940512506298464) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 81368021467156) (lf 3244321) (lf 3244321))) (node (node (lf 88255274378863047984037892) (lf 1117018060839911524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 1144014369366966326) (lf 62128917192783) (lf 62128917192783)) (node (lf 893027) (lf 1022438071625023508) (lf 893027) (lf 893027)) (node (lf 3490133) (lf 972862187813453850) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598033) (lf 136348368306220) (lf 990906273405468734) (lf 598033)) (node (lf 1466419) (lf 1144030862041055276) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 9371954907919625748556) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023603) (lf 127558583386168) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 119855693643834) (lf 14026940559) (lf 14026940559)) (node (lf 14161584323) (lf 8855446057362144362542) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 9150621005030519259220) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065756268) (lf 675618013189423118) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269909) (lf 1026937272199315540) (lf 1269909) (lf 1269909)) (node (lf 6107537483) (lf 125352647884852) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 1117019159747559526) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 990873288056487956) (lf 3506477) (lf 3506477))) (node (node (lf 100617059377319) (lf 131949717749765) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178579089) (lf 8322138170) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958091) (lf 1022407285701640218) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 120952453464096) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384601) (lf 1116988374025961518) (lf 1384601) (lf 1384601)) (node (lf 34638441930775) (lf 123153624596524) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764553) (lf 981902372551442510) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852564533) (lf 1022435875957178438) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 963882479369502796) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 100063880069172) (lf 125907840311491) (lf 125907840311491)) (node (lf 745551) (lf 8486529212276024311894) (lf 745551) (lf 745551)) (node (lf 2040033) (lf 1044913185855111182) (lf 2040033) (lf 2040033))) (node (node (lf 4228128783) (lf 1026938371845161046) (lf 4228128783) (lf 4228128783)) (node (lf 51132458639373) (lf 7896125297933001785398) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 124803965452300) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 1044917583901622294) (lf 3277113) (lf 3277113))) (node (node (lf 3288670245) (lf 963865983540641836) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 1035951066443415610) (lf 14698602707) (lf 14698602707)) (node (lf 8389500973) (lf 16844832800) (lf 8389500973) (lf 8389500973)) (node (lf 3359091) (lf 1044943972181000224) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 1044956066809085984) (lf 155659)) (node (lf 7046897705) (lf 95665833492524) (lf 7046897705) (lf 7046897705)) (node (lf 1744981) (lf 1117018059967332410) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 124809065988128) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 8925954100) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 1144046255204073516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 1144031961552699470) (lf 123709622509721) (lf 123709622509721)) (node (lf 136355885383892) (lf 990906273875329104) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 46732801122323) (lf 1008918475777507404) (lf 46732801122323) (lf 46732801122323)) (node (lf 7822338331541218279556) (lf 119852807700532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1040463) (lf 8855473100950141190230) (lf 1040463) (lf 1040463)) (node (lf 3416479) (lf 7305658328797149446158) (lf 3416479) (lf 3416479))) (node (node (lf 221207) (lf 1144031962022789206) (lf 221207) (lf 221207)) (node (lf 114912724082885) (lf 981884780365332534) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 1022435872064864268) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 7305658333195195957270) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1044926379994841126) (lf 1597579)) (node (lf 11068532859376786292748) (lf 1008906378532012076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134705007239381) (lf 112158508171340) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788341934) (lf 124805710217254) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9887797105876965343236) (lf 139646903238708) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511025036863824265240) (lf 1008901980485533742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 1144040757645852750) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783975) (lf 76969035431948) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 117656670355534) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1035937878814244998) (lf 981901273039798324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101272273) (lf 9371981937213971415130) (lf 15101272273) (lf 15101272273)) (node (lf 3162383) (lf 8560181040999756775438) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 44535523139655) (lf 1008906380411404342) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803301) (lf 1022399588717477908) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457357) (lf 936833390257373210) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 112159112134700) (lf 127550328651832) (lf 188423)) (node (lf 130853629116558) (lf 112158508154924) (lf 130853629116558) (lf 130853629116558)) (node (lf 7986683991) (lf 9371909871923351961676) (lf 7986683991) (lf 7986683991)) (node (lf 974899) (lf 124809334456368) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 1144014369366392837) (lf 1140973581) (lf 1140973581)) (node (lf 4228309039) (lf 8265096203806836424750) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057741) (lf 8412724220483030745172) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712114409) (lf 8560226075896518934540) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893333) (lf 9060712526) (lf 10268893333) (lf 10268893333)) (node (lf 14027399367) (lf 119855089664052) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 1144037459111149664) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 1044916484389994516) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 1144039658604183652) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843418129) (lf 1026932871938015290) (lf 62127843418129) (lf 62127843418129)) (node (lf 811083) (lf 124804636475414) (lf 811083) (lf 811083)) (node (lf 3293529) (lf 972867685371379744) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1187975) (lf 139646432804871) (lf 8560262135479863541828) (lf 1187975)) (node (lf 3959840787) (lf 117656066375724) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348821) (lf 8855473095452583051340) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 118753900298302) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 136348368306234) (lf 1812111379) (lf 1812111379)) (node (lf 55530236715075) (lf 9371972905825460846638) (lf 55530236715075) (lf 55530236715075)) (node (lf 794715) (lf 1117009264142909524) (lf 794715) (lf 794715)) (node (lf 2089087) (lf 8559964868217642598414) (lf 2089087) (lf 2089087))) (node (node (lf 1220749) (lf 1117009264746889300) (lf 1220749) (lf 1220749)) (node (lf 14698520779) (lf 1144040757645852724) (lf 14698520779) (lf 14698520779)) (node (lf 108202919607636519910162470) (lf 1144046255204171888) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3309873) (lf 693636808134836246) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 1144046255808168048) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898653840) (lf 1144030862041055290) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056363) (lf 1022424877887946778) (lf 2056363) (lf 2056363)) (node (lf 3211625) (lf 107756703432736) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 90164114685988) (lf 548883)) (node (lf 127554691580068) (lf 112155286732844) (lf 127554691580068) (lf 127554691580068)) (node (lf 51133264076869) (lf 1144046255204073530) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584210991) (lf 138004279394336) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 116557158711348) (lf 5033385995) (lf 5033385995)) (node (lf 100617327796375) (lf 95661404356654) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 1117012562409111630) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147479) (lf 1022438076188426328) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 1035940073541779532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412670172896167501956) (lf 963882476215304244) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510321697) (lf 9372026971011221946454) (lf 6510321697) (lf 6510321697)) (node (lf 3178761) (lf 1044913185855242254) (lf 3178761) (lf 3178761))) (node (node (lf 4228046863) (lf 1026940570734198874) (lf 4228046863) (lf 4228046863)) (node (lf 130306155323589) (lf 9371900852629469298742) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 1022399588314824718) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 990874387568066582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 114354578456624) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 117653516009516) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704738771093) (lf 8265096220299510841420) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 1022425978204897318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 100064484245558) (lf 13758472331) (lf 13758472331)) (node (lf 32439015923739) (lf 918829986730311726) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820175514) (lf 136347764326478) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16577781943) (lf 990868890009731084) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 123154228576334) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 116556554731572) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 1144034160576266330) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 675621311724306452) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 123153624596487) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465167) (lf 9371972910223507357750) (lf 5436465167) (lf 5436465167)) (node (lf 9150666052579048063176) (lf 124804502257684) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 7969732114849716273178) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 119855693643820) (lf 1044943972181000248) (lf 1237127)) (node (lf 62125695688721) (lf 125351037091884) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748167) (lf 9150566957436944203852) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 124807723647032) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 112159112134714) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 963865986091106350) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 1008922873085821012) (lf 15101305051) (lf 15101305051)) (node (lf 1024123) (lf 666610812324053006) (lf 1024123) (lf 1024123))) (node (node (lf 6107389979) (lf 963886877416013908) (lf 6107389979) (lf 6107389979)) (node (lf 14564270277) (lf 1080987063388209204) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 1080989263216902244) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 936830091722620948) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 1117019160485757030) (lf 1368103) (lf 1368103)) (node (lf 101553901283135817486237712) (lf 116553870327866) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125)) (node (lf 3539291) (lf 891803990382395424) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187973) (lf 95666437734446) (lf 8117540284307098763344) (lf 1187973)) (node (lf 31339638464533) (lf 1117012562409111596) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 9372026965513663807564) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131109) (lf 138004279394366) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570256915) (lf 139646432919559) (lf 5570256915) (lf 5570256915)) (node (lf 55531042054213) (lf 9372062977818008420398) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523620431) (lf 8855419057754612645974) (lf 8523620431) (lf 8523620431)) (node (lf 17114800369) (lf 738668406630514702) (lf 17114800369) (lf 17114800369))) (node (node (lf 2214813719) (lf 1144030862511161428) (lf 2214813719) (lf 2214813719)) (node (lf 1679437) (lf 1144050653250650164) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 1022398488668962828) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 8559982887014198624278) (lf 3522869) (lf 3522869))) (node (node (lf 8486322024707362447494) (lf 1144050653250650119) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5839167571) (lf 117656066375738) (lf 5839167571) (lf 5839167571)) (node (lf 8389533805) (lf 1044959918455324698) (lf 8389533805) (lf 8389533805)) (node (lf 3457387) (lf 120952453578784) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1044925280483262500) (lf 1335429)) (node (lf 3959808043) (lf 123151745187884) (lf 3959808043) (lf 3959808043)) (node (lf 102762974726248130400632900) (lf 954875276826361932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 124805576114212) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 123151745187847) (lf 11476787339) (lf 11476787339)) (node (lf 1107986125593821334) (lf 1026916379263402030) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930329) (lf 1080987063388209230) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800631) (lf 639588117061419020) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 112158508154885) (lf 14295441557) (lf 14295441557)) (node (lf 98530627489893313900199942) (lf 1144026463994478644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800657) (lf 8486511200076538052698) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 936826793187852302) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 1144034160575987717) (lf 6509830169) (lf 6509830169)) (node (lf 130306155323533) (lf 9371909859828724056118) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 124804099670030) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 1044917583901868054) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 9060171781) (lf 936856480001851440) (lf 303109)) (node (lf 34637770711055) (lf 112155421147180) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 9150539935839179931724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 15234170928) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301985295) (lf 981884783251111990) (lf 5301985295) (lf 5301985295)) (node (lf 11585104749883086422042) (lf 981880382318821422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555817045) (lf 963886876812034132) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440295481) (lf 990868890009862156) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410071) (lf 126452897726542) (lf 3825410071) (lf 3825410071)) (node (lf 7047028807) (lf 1035945568885194804) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 8855473106447699329120) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 7674539170375017906196) (lf 3162391) (lf 3162391))) (node (node (lf 55528894308389) (lf 1035953267681312868) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 9372026953419035902006) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 1022425976996937748) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277139) (lf 1044919782925008922) (lf 3277139) (lf 3277139)))) (node (node (node (lf 598023) (lf 125353251864620) (lf 936856480001851454) (lf 598023)) (node (lf 91882494582086001678942224) (lf 981901273039798316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 8486511192379956658252) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 124809065988152) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 116557158711354) (lf 5436088337) (lf 5436088337)) (node (lf 97322144410151951708749891) (lf 9371927869829187059758) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890928845) (lf 1026937271595335764) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089211) (lf 675618011578810382) (lf 2089211) (lf 2089211))) (node (node (lf 14698111115) (lf 1008922873689800788) (lf 14698111115) (lf 14698111115)) (node (lf 15638143177) (lf 1035953265466703924) (lf 15638143177) (lf 15638143177)) (node (lf 8707908163813707907236) (lf 1144039658134405220) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 990873288056438804) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120682653817520134) (lf 1144040758115811430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085556937) (lf 126450682937402) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941675) (lf 1044959918186889238) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 107756703318048) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253521) (lf 1008901982968873006) (lf 1253521) (lf 1253521)) (node (lf 11363716796102272647188) (lf 1035951066443415596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103972048137830297584074776) (lf 1080980466318344270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566549) (lf 1022438074846249028) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 112159246368844) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115943859833552900) (lf 963870381587218484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523571287) (lf 9150593984532266614870) (lf 8523571287) (lf 8523571287)) (node (lf 2089185) (lf 936826793187606542) (lf 2089185) (lf 2089185))) (node (node (lf 2214780943) (lf 1008923973201428566) (lf 2214780943) (lf 2214780943)) (node (lf 51132727140421) (lf 100063880101942) (lf 51132727140421) (lf 51132727140421)) (node (lf 8781695141208057757862) (lf 1022407284762116108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178809) (lf 936831191234117654) (lf 3178809) (lf 3178809))) (node (node (lf 3288670247) (lf 139646433460231) (lf 3288670247) (lf 3288670247)) (node (lf 14430150867) (lf 119855089664058) (lf 14430150867) (lf 14430150867)) (node (lf 7315693645) (lf 16844718112) (lf 7315693645) (lf 7315693645)) (node (lf 3441009) (lf 990899676335603744) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 8117540260117842952228) (lf 1335431)) (node (lf 26941055131661) (lf 139646432870444) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1026932871938031692) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 1022431475628900388) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 136348368306228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 8264961095818015064110) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150562459341049888920) (lf 1080989262411497550) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113039213253971785714155574) (lf 675616913677795340) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 84023517546404981246148614) (lf 1144026463994478599) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217821735768159698950) (lf 131948912164916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944727638820388896) (lf 9371954915616207143002) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244301) (lf 7305793436785970806798) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1026943869269082208) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 9371927874227233570870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659625) (lf 1022431474152505358) (lf 128108608659625) (lf 128108608659625)) (node (lf 3260743) (lf 8117504223624242528278) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3490021381) (lf 990906273405468720) (lf 1351813)) (node (lf 96218744414351) (lf 1026932871938015276) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 8486466156383682871372) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 114355853721648) (lf 958563) (lf 958563))) (node (node (lf 79174434898054) (lf 1035927978779656246) (lf 79174434898054) (lf 79174434898054)) (node (lf 69823216705591) (lf 1116988373153202222) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718605909) (lf 8855419056655101018196) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872496543863466033208) (lf 8117450174931155845132) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893717) (lf 136348368306254) (lf 5972893717) (lf 5972893717)) (node (lf 5973352521) (lf 1008926169741606964) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1080987064193646688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 882786895388737556) (lf 3326241) (lf 3326241))) (node (node (lf 88255274414891845003001860) (lf 1117018059967332359) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843434513) (lf 112155421147194) (lf 62127843434513) (lf 62127843434513)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003)) (node (lf 3178841) (lf 7969930273233320935450) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335897) (lf 8321859589) (lf 1044949469739221054) (lf 335897)) (node (lf 3691421747) (lf 981902372551442476) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 8486529206778466173004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056419) (lf 124807723647038) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 123154228576314) (lf 14026940557) (lf 14026940557)) (node (lf 13624729795) (lf 9150593962542034059310) (lf 13624729795) (lf 13624729795)) (node (lf 1008927827197329612) (lf 1035944470850093140) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 1711436586065756252) (lf 675618013592076302) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14832328853) (lf 1026937272333533268) (lf 14832328853) (lf 14832328853)) (node (lf 6107553867) (lf 1144039658134208564) (lf 6107553867) (lf 6107553867)) (node (lf 65427989127207) (lf 9372063008604333998182) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522861) (lf 1044916484390240276) (lf 3522861) (lf 3522861))) (node (node (lf 127005338443943) (lf 131950321827952) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353681) (lf 139646433083450) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958059) (lf 124804904910874) (lf 1958059) (lf 1958059)) (node (lf 3506533) (lf 127550328537120) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646745) (lf 95666438111278) (lf 1646745) (lf 1646745)) (node (lf 65425170178103) (lf 1144037459110920236) (lf 65425170178103) (lf 65425170178103)) (node (lf 136903762043093) (lf 1008923970718318670) (lf 136903762043093) (lf 136903762043093)) (node (lf 7852433461) (lf 1022438074980466758) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 1144014369366392884) (lf 125908377182403) (lf 125908377182403)) (node (lf 1040475) (lf 8855464093750886432854) (lf 1040475) (lf 1040475)) (node (lf 1974497) (lf 738668407972724750) (lf 1974497) (lf 1974497))) (node (node (lf 270351) (lf 1035945571099918422) (lf 270351) (lf 270351)) (node (lf 100344827939109294114947140) (lf 8043699250522946633782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243941) (lf 124803965501452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309881) (lf 738672806019235862) (lf 3309881) (lf 3309881))) (node (node (lf 3825541157) (lf 981880382318559276) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 1080987063388209210) (lf 14430134467) (lf 14430134467)) (node (lf 7315497005) (lf 124807723647008) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 972891874627551264) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p27695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7aa0f6c05103d907c602881f08653014c194432d80a60cb2193c053064d0c9602983248657014c19546ed8dae1bb22d8c6d70b6107be02881ee895f1b6425744ad8db212b2259c6d9096512ae36c84aa89631b6425841af8a7606ba171c53905c5030e02680c28af714dc2bd4129809e04a2095c04f025504be027812e825b013c09640c1809a030205ec04d017902fe02680be816700ec0594119807a0462093c04f024d155629a85548ab314d42ac45798a6e15e22bbc5370aed15d629b85748ae714dc2b941c5807e07120e6c03f0399072601f81c8839700fc0e5430980820c22183c041060d0c36020830c86170104185430f80820c3a843c6cf210d155e29a85568ab714d42ad4bf78d9e2fda8a1c6cf22a143b636c90eca1e700fc8a145538c02154a86ec6d921e541de02890dc9f6f010483b47038e06004a787c0d90ef910067db8fdf02e23c3a1ffc3ff080200ba8acc5e322b1447e09f8039223d45662f0809f21a9455e308856485bf0b7c1935155813202fa5fbc6d30daa2fda8a9c5f9037208928a8c6d30da234ba8a7c05308b545368a684ef09d632128a6cc9b0a0233e224bc49709de13946484497993613ec68e4495892a125a8a5c68307f219a28a1c06b003e0722386c6cf0e191a6e29786150d36450a8a4c675228f085c8a0514586b6436a8a0c2c32281450e0e88564a28318643d5c6cf0f5544fe09e877ca17f00f402090bea27b19d42fa852d0d9e1f5c3b4881b0a8a09dc20a86e2a27719d42fa86dd8d9e1b7289cc76d0eb71fec3ad50bf891e10d2840c03b00820f641d246df8d9e1b7a413c21721011eae36e90bf104d1e063fd87aa8e1b1c343c0511f8826447a89bc6d5042e0aec158513584e61f763ee87fb0ed944ce3ed88110eb144c63b187869d9f3bcc1378ecea25f07d471a5115a22a0192896c065222a02b2895c61d0ae9169e1fc84d30875154e29a86810b4e154a894c4fb1091449e27d884ea24b1fec3ee4901920213ec4794713900e1c4c032512387a643fe87f8064a207019488181baa2431f6c40888208e6f205c39b4497892e020a3ffc81f0ffe193a38ac71500c9447e88c810d223b1f04396c8190e59446e2608c5ca2330cec23c511780ca029488ad1070e211f0e3e1880722271cf40cd511189764442624ccb909923122888c4c1097e30ba887d10f09c2138c2728c86a21f443c64e84f519f5443e27b84fb18fd42be644850119d912e685784b918b612f466744b9896e12e461c50af9a3a31442618cc28e3b42bc38e510d86621df23bac8110ee9442e33e8801902220043275109900e1f0a393c8170e4d441e40c871c997712ec65d5105933e268c04151038e8a1c4238ac715021a1fc439850b780ca42dc3e250ffa1fe1c4a880c33f0286147423c83d50f8643fe40387ae8e8f201c3a349c9938e272404150fd87fa0b84192443d83fa06ea21ac4350caa10f23c5c78b0f1e1f3a87dc78f0f151f963fd87e4a19b1b5415f90cca1f31b5413282bd0561209e41387810dd31b443748647056143de3148700a1eb424440d50f38bc2198c25850f1862a158a877c351010543b61b383f909a212c2875d0b700c943a639e877b900e1dea40ec20d0b6d1dfe3e8877e8f9311ec3e447ef8ae216d22e6c7ef0b991c1e383881ca1cf0eec31a470d8e1a206c36e47d38dee2dba3e4c3f708b91c2e41487c88db71c2c3e9449d81f204ba24cc49900fe1272230c5fb0db5116e230865b08b5439630c86d10d2e0b2437446db8da21b6c38490e38da21a4c30886e88ad714bc2b550e188f614a2372c6770dc9437e10582090aa9437629b853b03d51fae38687eb0b99436e37190d98b9a206c41487ea8f9b1c2c3e650d786d20d9401750d58a7214ec01747a78ff61e9a869c63321a3207440f87f4a01f081c100900ea19f182c3c1c6d10dd11d861db824b0c691c2685f8826876314bc3c187870e0e1c243b087e30fde08f42b583b10b991fb63f685cca19b099415850cb842e099415c50c98292049a863c3b70c6143162838b20a1870ff423150c18f9242fe414881a8ec71fec3b150bd818603040118077025142ee0788118a1731a94366477d855201943be90b78fe21c5285ac26b0cd203f414a50b385b20c9a0e3c03f0412071a858c72d215f206439d40f787fa12b207ac0f701ea19a2856c1270d6204a2839c6af20e542ae1a383e4a15319743338458a14f429c7e982071fbd429e10182051fc9071e0d281c6a143014c85050a59fd20cdc7f8509fa13e3fe419c9002a14738041998e02a1430b7c192509f86820cf47f95071a0e20cac1a28347073542761b385eaa137014c1a580828e8b20643a25099841201440d281ec8f37205c3cd509787ae020a84ad0950dc6206c38687810ffa0ac42e4864ea12b16f42e0864f056220044088784a1271a8c2448458a12320a43c041db84d2076c14943e78da2099434b82b9210a1ba21f0c3e100f60f9a83fc52d0cfa17e483f508f8a6a154a846c6b10cd1422e36c83670961422629a83050ab5421e33c85fd0db942164159083903e1e0a840c261056141fe0dc8544a0fb0d442db47ed903e1fb283dc66d0bf61b7283cc265056d41de16c83450d021a0c18542b58da6053c15a50759052209a839c5370c46079c2bd507185be0cb22d8c6ab0dd916be2d780810b61) (q (ReplayFast.packedGroup 6 0xcbc2408487047e0f8c7f5833306723fa47f382d9060d08fe90e8fe7090210fc0a48f7502963cf40728fe100c2018c197823f1fd60ccc1a08fe91fe20b64859830b0ae214f42a68fcd1f860a040cf826f023e06fc3a58738847f48747f384870902052403b807d065e0e1c1c783e90c72429422982d921660c2c31b861d0aea08fc0d5807d0cae07142aa423f83563dd414a81e9047e487e0c88ef4a43b121c03b832f067a0ce47f88feb243718e41f452198c720faa90bcfeb06723f9a90ac45503223dd2909c6cb0b6d18de1978dfb1bfa0fa41f186030bd618dc30e8327214948461978333067e3fa47f682d9064a11547ba83af1dea48448ba81871f4948466fe8dfb06663fa419f8fed065e0b64192844f06823fc4859856f242619a42b6857100a601049088fa5012a03fc017821b0485484e2a4842b061548461998fe9067e3fb419782d9064a11540c38f74a41f024406d80bea41b199432c82968dd31b5490585cd0f0e20bc374520b8c86192c904c783210b421415850d3a1a61b8a877c04121dd481e2a6830ea40b02440595203a406332425d8cbca407131425f8d16a4030ff422e51ff8b761e0a8fec717101547ee13287fca3f344842a051f7819603247ec43d181ae033477843cb879601741e851f5867e3a2a1e7c1f5079d1e4673e8e310ac23a422ccc7110f2216628f9c5fd0cee1b728f8d17b0dbd0ffe1ff845c90130d1440451ef833e06ea8f6c4dd086d47ae020803b073d47a63b58274a3cf0ee462051e5840243aa8f1c67722dd47862fb91c8a3bf1c8439851dd86ba0e1214dc1e70535476e07c8128a3b3097c14451d797b20ee45e442b5842e0ad28eac1b90cfa150a8e9c68d1001474613481eaa39f170415b51cd829e0ada8e5c1b904e5290e2fd8a42a3930bc42a251c78cf245ba8e2c091005d470e31286eca383051c0934a438bfa290a11ec23d03060a328dfc21521f146f605b861b047546ee38b881aa373020403e84a2a36f19b48ad51b5829204b28d9c437086a46c63428308a35f0fdc21b42fb85f610ca8d6c6a90dd9425633b86de97172e2c37b9094a3571cb438751a980ee128a8d3c6050615469610a8261056d468e35f87b50f0946861b384d50961467e10a82b6a1ff06b413643cfa1fe0f3a8cec5f50cea1b8a8cdc097018544061b39100a3332084371519785ba0c1a8cac78f0f5d464e1fc84328e131c2436e5191835207128c7c2d90649463636e90f505651eee3d387baa3171884353857b0ae6082c2dc518987ee10ca05dc21d017609128c3c0f9215945ce3429172a30b0bcc3cc8064a30719bc2a051818ff245fe35d87b1101545f604a80bca12b42545db517b8e0e20325c5cb8b174545e61228247043607b28bbc7670e2145d604a80c2a2e7173c84751718e221d9c12c48178bee205a8b7c5fd0dc506660cc877ca2db047c39b8704a2d71a14847516989ae0c141fb847b0d0a10ca8b3c095017d4596268916387f212aa8b0c54122bf105c8aec7b90fbd456e26391578bf61b8a8aac6050d0a0c1484748198cee20625c5c4f11715452e86086e2a25b03740605101899a12aa878c3fd099e12aa865c2030ef942f687a87daa12b141c5c5507981f2049a838c66d0db920a6338846d0d75209e388876704b5207e1fe84aa9033131436f481785e21502408c46b0d75203e10b82b890130b64194480782821df2402c4690d750ec630d83b0900700cc89647fd8d9e42523fdc0d722011fe634c90f08fe3014c83843e7857e0f9a3f4c52f22ad1f8636c914a8fb71b54413443d806e10f23ecc04f21791f5615d90ca8ad314bc2b445678a5e159a2a0c52d0a81042e01a810a8ac714bc2b141bd806e06f20dfc037037d06ee01b81ba85ef00e417b42f580720bd2179c03905e502a601980a8815700cc05540a580660292053c033014d02b601980ac823f011c08f410f806a043a05cc0450171075602481d483af01240eb41d38092074a088c03502210be601c82f8838300dc0e041d980920762086c03502191f4636a90788633012c18c431b80960c6a18bc04b062d0c7e025831e863b012c18e45658a5e15923d2c81f0f491ef640f87d88e2f20a438b41a39052068a3d8c8290fc11dc641487708f2f1fc43cb47498fe21d22390c7f10e411e7e3f887b08f3b1fc43cf4013900e004a3cac8070f291d4640387508e5f201c397478f900e1e723b7c78f0edd1d7e3c7875e85af1f5416b47b98faa1ef23d4c7d50f5117363fd85cc8f6f1fec3fc47b59022203a3b5c8110ed51e8e40887b88f1b20443ed43638f1a0d8a3ccc78d0f311e863c687b48f271e343d0469f8fa21a7a3c8c7d10fd11d9e3e887668ea71f443a9474b8fa21d2a3a6c8190f251c0e40b87028e83205c3a6469f90121a7a327c8050c9d1c66401864e8e2f1ff432743f58f6e0fd21b1c7a306c50b5e3c882d683471d040d140658e320192388c71700c91c3e38880648e0b1c3c03240138e0a004a158c6d505610ae636a82b885671b5415942b78daa0ada371c6cf0dc51b8636786e0a0f71b3c83d44a98da612a22a1c52d0a851516296854485bf014c16f5151809a4552864c04f219144ae29b912aa103180c84050fd80a643f2856c04f2159437e29a90dea17700f485d50b380a642ca24ec04f093903de36c80f683d301440f441eb80a2) (ReplayFast.packedGroup 6 0x88c00880091e7a0c7c1058fcd033e08fc02c805700c61c7c38d8747037a0b9c08c80e301e61c0c0448fa482bf0294056808906fa3e940af8fee887b06c4111801100123cf418f820b1f9a067c04b8fed047e10b421e802b023110f602e8063065e152218fc03d012e3fb411f832f2136020c7f4805106623f347f3819f085a0c7a004c22300c2017421e8009001a029438f872f2442042a21ec22324420f2e030805d00c606ec3a587330e46042c00380a4863f0174031832f009a008477a830b010e14f491341e980c20174004800d0b4506c611180971fda018402e8063065e3fc4852833d1fce0b640d88407085a3cf40f4871f014a02b4003800906de043418487310a7a1d240de41e9812e3fb419e8fe7085a3cf42038061063d06c68528ff1067a3f9c16c83411fd606c404b8fed047e0cbc18583070c0a155434080a98a4e128a008c2230362025c7f6823f065e00447f890a506820cf47f58fe705b202a418583070c0a0f6c2aa8681094502a606e8ef5010e025c7f6832f085a1d0c79e80e51eea11548c7401180223cf40f48fe706723fac06e8ef5010e01e4111805d0ae20bb4054871f0e461c6c3a3876707960034910843c8ae3004479e81e91fce0ce47f580dd1dea088c0318571244207022b8c08700ba4892008c1e91fce0ce47f580dd1dea021c111805d244a01e40f48fe706723fac06e8ef50022003407183311fd2088c04b8fed047e018c19781bd0a7a0bb408c82570aba15c43a78fcc84af01e42da847f0655004604383311fd2088c04b8fed00ba018c19780a50e3e1c8c38d87470ece0f2c0de819d0022067c7e6857103d608ac12b85a10c520cac23f85b68b4308fc1978119217600ac7ba8329087e16821e5c3311fd2017402c805700c60cbc29e82e70e0606740cf8fcd0ae207ac2d9822b0c52095a0f4c22300ba018c19781e9000e00240438ef501ba3fac1998fe905b20f2c2a4c30b060e14f41b781bd0e8e1c7c05643cb812e3fb4030805d080e10b42128f3d1fde04341bd87310e4202b20f4c223012e3fb4030805d03d2101c2168f3d014a1c7c18fc72f244204420f4c1e9012e3fb411f832f06160c3c16c82dd9fd20ccc7f583db1f6d07a603c8223012e3fb402e8063065e14f491581e906de02a438f87250e8e1e840de819f1f9a488c28483db1fd60ccc90883cb1fd218a42b8921283d3088c29e922b065e0c1c16c8fe903d20ccc77a80dd1fd507a619782230a7a48ac18382d91fd20b74167802d0056152403c80a1012e3fb411f805d1bf637f405a80e103223dd4916819f1f9a48bc1ef83b32466127c2db843f08ae1574334831f051e1e3c0f48729045602e2919c4850d8a04ac918c28f0cd148be24d84a308ae1674334828f03d948b6111805d00c6489a915c05d00c61d0c0069226a4531d2c3915227837a48963a3871f0149488e04b8fed047e0cbc7dbc6cb09451d0e04b8fed00c20174203842d1e7a168e05291df0219025e19d8fe7066a3fa416c833f1fd60d0c7f8832f012e3fbc1c683090b463bd406e92228b470cec7f3833f1fd6025c7f7838d06863fc419d8fe7066a3fa416c832f061215347e1853d067e3fac0318327244615742b880df1f9a3aa47ea819f04661d0a2b6c0e70219025e19a8fe906763f9c19790b3065e0cfc7f583351fd20cec7f382d906863fc4031855d0ada15c47e685a30c72025c1ed80dd01be0c2477a8ea91faa14f42a682331f86067c3a1c22303aa1d0c0de4097865e0cd47f4833b1fce014c19f8feb06863fc411f8dfb1bfa43bc1f2820d06de0e441c3838f1f863f5475485eb033e088c04b874f80ba018c119808703aa02a439cd1070e9d168e28583351fd20d0c7f8856f0ada0cbc19f8feb06763f9c37685711f9a014c11f85a301ba3bd41238fd504662ae42838ae28b4743bc2d183e8847f0cbc11f8fed067e3fac03b83431fe2486c11f8fed06763f9c19a8fe9067e3fac1a18ff100ee01f41978739244a3edc91341bf84de06fa913c2d9064a0fdc21b838d24460c227dbc2d90a923edc18483d90b71489608b8738a4470c9c2cd83e48e7308fc7f6833b1fce0cd47f482d9067e3fac1a18ff100c20174031832f060e0c2c1b783910a7a153419283271d523f0c21f855d0ae23f340cf92231e7a051c7ba8fe10502075c3a78753220e1ce408f8007014d488e11f8fed066a3fa41a18ff1065e0cec7f382d9064e15c47e6819f067e3fac1c68fef082206fc910c26f1fc1025e77a8097017d06fe0308063037e487408847438e821d0a90ec74b0e651686030805900ae1cdc381811f033e09e40f68fcc89270b64404859d061508fe11f8077065e18dc7f584931fce0cf41988ff11fd20cac2d084912435168690e80770b42149c1f445a187b2168424c521d80ee4872249c23f0c6e3fac03b832f0926487629383e28927124c01681491eea052c79e80e51fc201f403082fd243a1c7c397810b04de07247e1521d847e18dc7f583911d52124c1b7802700ee01740538087017e3bd2249c32f047e463c85286371fd605247ba814b1e7a03947f0806100ba018c90e836f07223aa4249830b0a7a15347e1826f02161cc43908749014e00240df4493847e18dc7f5832f231e429403e8305092618e42dc521d80ee0f8c24883068c6f0cbc19983391fd2463c7f3423f80ee))) (q (q (ReplayFast.packedGroup 6 0x1fc03e85b2a39f208c40d87b72122473c318522182ae0554017521f8c161a2c3c147ef86961fba85bd0b708e948662e785d70489485e3ce87c48fdf082c3f749bf8d7214fc4df521585b20c2a909c7970f89484607d8126a40f03ec0975205a15a48c409350bb828e42ea8cbc1a5038946062ad820d211d45961e183bd155d44ae30282fd0ab515be337856e8dcb0bc437251138d2e1e0a869c3670955429621c8399086d422640586be8ff314bc3fc4fefa18212a27f4c6e322f61aea7e6c5630d760c4423284589f6f1d043184ea98c1a14bc2c291808f631ec440d4a5b90461edc318483187fa11623e1c71322251d962c486ba8eab1ed435d474fa1f620c43c1474b8d0a42223a3c0d104aa029488387648abb157435d47438f061714158440d8ed61ed44008275081a1afa3a0c7b50fed1ce635685728e33173438c46e58a820dfc362c7a90fbd18de12f87168b530d4418445a5842a0ac22d1c36706d60c222d0c7bd0fe9167e2ae86bc8ae30fdc250456f8b1215022aec7bd1019154683a87828a9315fc2a044958cb61b32249c6790db9114e1fe91a0889f1314372443d887a113c52b84bb14b5113e25b84c514e110f652c8a6b097e29f207ec26f037503ee07e80fb0cd10f7e10d81e30c46090a031c0630e090e962e785dd073d0e761d285d507390e5e0858395854e0e2e3bf873283ab15840ea831d0f261d52031c74103a608ac05e405b80c6017c02d87c308e90cae16882f2863f1884376430f85e61e6439242f78b6e01f425042e780ee128216ec39507d50b3e1b391648533194432d84368523173c2ee83a084af15fc684423f810201e41f441df8bde434a0dfc3370e2506c6357862303ce15d2076c38b072e17aa04bc051028e03c404181dd024d016614c865d0521004620f842b0cd100267ea81b100b23fa41998feb00123aa41988fe70722037c008803b012e3fb411f832f04ae101c2168f3d03be0c2429e854d1f8603b4877820b1f9a3f840cf81be81db013c02680ec84af0c3c183849b093e00842d68494836301647f483331fd6002475483311fce0e4406f8011012e3fb411f832f0362013c8778257061e16b4054425780b23fa41998feb00123aa41988fe70722037c00880971fda0cbc23d83eb0b52077c18441b180b23fa41998feb00123aa41988fe70722037c00880971fda0cbc0d8847b2431077e02c8fe906663fac0048ea906623f9c1c880df004e02ca0d8c32f012e3fb40048ea9002201647f483311fce0ccc7f58391036208fc05441b18d8a11fc8cb846280b306c419780591fd60ce48598fe683af1f9438c4059847e025c7f6832f00b202a40048ea90022025c3658fec836301640048ea9002200ec04b8fed047e0cbc0d8849f092616947f3909b0672037c7f541b180123aa402c81b100220cbc11f80971fda00ec22a832303ae426c2cf830b1fce0ce42938fea83af3dd406d921e8363004401d80971fda08fc19784a3093616742d2832321360c2c06f921680b3002475480971fda01647f5863708aa483c076d21f1ee9017606d920480b30024754801101be025c7f6832f00b211ec90d405980123aa4008823f0076037c84d80971fda0cbc19585a50a4e1282008c0971fda0cbc7f890a506820cf47f58fe701be0e4416c8307231e11ec1f14009812e3fb411f832f1bf637f405080091f8600fc008805903623fc48528341067a014c7f58fe705b20c2c1838551071a0c94229844f0cd206a402e8ef501da00bc04a816c836301640048fc3007e025c7f6823f065e08340eb8fe7240e06c401082d905ba020a0ebc0091f86083402c803f012e3fb411f833106723fa47f5909b01ba3bd436583311fd2025c7f6823f065e017424f41b18a9a0c2a0cec0ff0cd103b6011801d01ba02f4041918f2166188c0ef84530ae901660048fc3012e3fb419780591fe242941a0833d1fd63f9c07680790412463c859847b08a644ac1f4415f81ca0432076d0a51fe20cf47f383411fd6014c01f823f065e020c06e8ef5231e017604b92151fd901660048fc3041a016434281cc80b300247e1820d012e3fb411f832f1bf637f402c8fe906660cc47f58fe7083e153402e86c50b7216d435684a107b20f7c184802121dd016604b8fed065e01642b78453065501660048fc3041a025c7f68dfb1bfa01647f3841f0a9a017633481a9039101660048fc3041a08fc01f909b06723fac06e8ef5038a021c0048fc3012e3fb402e8063065e37ec6fe802d033a06940d48fcd0cd208cc20e844f1fde0ca41be855d014e1ce40ea401180123f0c01f80971fda08fc02e832f1bf637f40ae8fa5011201642168429084210bc7f38fef067a0cc41be8ff11fd2029c10680530e3e020c3ca80110ade4644334405980123f0c04b8fed047e0cbc6fd8dfd00b23f9c19e83311fe23fa40768119041a00a407a854b039103b63628453093d01660048fc3012e3fb411f832f1bf637f408c802b061615342a890a501ea114c8c740578a9a16e2008c40704ae14f417b82cf064d002621e8fe706623fa40d882230022002479e831f04163f340cf80971fda08fc02e805900ae018c197815f08523fbc1be80ad0e3e1d1c3a881bd05ce04540ae8fa50112004c0768f7508aa04ac13c81d70aba0caa0afc43d1fce002479e822300ba057c21e8fe70362) (ReplayFast.packedGroup 6 0x64477c4f559eae104420a90489df73bec0c88f7a9ea73d4c2078f549ac718348734d599fa605d47d84d4f9ac6353c2c08d58a67316246ae5337893e14a299ac3f106ba12a2999c2890ee2202a998c5a10c654cbe38b87d6860f183c31942db85b60c1a996c4cf01ed4cae2aa8559068a0b643028306a6531a3c23486be8233052c08c53278b12412a992c053064600ba991c57f1ac141560a4812885371abc14d504b8b0a35327abd0551eae104c825532187e212a2864d0a92192118a86fd0df03d54c7e36983f10ffd41f686f855520fa156a754c6711d514c762ad918103894c6e0f38292a63315f431950fd843607840d750a1836241cc1a590fd214212c298bc5f50cea150a98ac4cf2627425c91084ad095e1014988c36d005d4c3e0f281aea12f100c1b584aa92c714dc4b190d487b70f6c84b530d8dba43d487c530b842e185492ec6d524b94c261099152a60f188c0f38242a60b4bf4979c81b0b8a4bca981d073255a06c2980c67d0b124b72880c3fd22014bfe109824b210e454c3afc75f10494bf63848782a17b42f424945a584c21692668c58919a14b7614f86910d794a4609d9290a22717bc88952138676484a943c1ff250d4a6e069929aa5270cc4949522983ea48a21cbc13d072d075619b81d48e9f1a5c3a752db86864b7217bc35705ed482e2e1920a812f00f404b431f8d520c7a96cc34325b54a7e09e92d8a51704f4945410d8276043207ec1ff01f9068e29981a285af14c416b454d841a15320a3c147253d015e1068056a3df07d48f7456f8bda15ba3fcc6130ff147de06691f687a303641e84a438bde290a3f4c6930fd11f5636a87d4a42b0d1490a523d869e48f297dc6a7063d4be61a382dea1670d14859474f857e1d3c86651138e12444a88ec13f22394bde0e78292a5eb43ec41286dea5e7424415852f186ce135425752ef94b217f466752ed8f160ada2ddc5bb0b824822975c35709451dce3ff8773050d4ba634285588a9b0d442a65217888a1444974921708e94ba622283a9062d15e63568578a5cf1a042aa52e5801602e2971c051005e079409352e181ba459a96fc48508b54b7610381450e254b6e0a286b908f10f2e01c87950e26001417941e983d20f2a96cc26f02211c7638e819aa5af18a41f2518ba31616ba04ec6a308c5026e04e809b0bd54b5606e83e2a5a717ec1ae84c106fd484e90982f2a5a30d6c1bf464588da131435f8645082d177e1a3832685cf0b9c64384fd19e50b9e28184f91925091e03d82e68483091c2ef8240a59f14bc30487eaa59b16740d851a7a34e0e82965c823224a1512964c5390a6a0c2a2a4c5ed0a914b1e32b82949d531a642348ea8a58b17bc249415f8266057a94dd29707524a6a0ced0eb0f8a11da080c10103394b0e1bd92c1810e4b023a5c6050e954b0606380a6a57f045425152bd8c0a155295dc3a9254d4ae602587c2a56f18a41f046c38d921b0c07d52b584de0aaa959c0dd017d15362a685b4a427484c23a52b186a20c2a957c34b06514ab61a58324a557034c1bc80a6a5530224053529b8f5e1eb43c7910725364a9e1998316a54b134c951c3f909614a8639d819aa53f03c4094529d87f212b294dc00b014d06fe02581bea533005400d8082a52f0ccc1d483cca52b0df4053529380960b448c2456d827615b2948c03503361cec39e872d0e26000c086528f8412465a38ac0350e294a3601a813f067e1c52888c14923b531261fb8462985b0d4c29383ea8973444425c8c49098a131c6165111a22212e2914c0ab245247ba945c0e704de042a02bc35100ad4a2638892878efe0a9a88ec10d223a11d2942c0f921914a0e1fb847f0d0610e2940c3e907c649fe30183a2a31f0d148c7527d8896375a93dcd850a3a361a734ce690a3a399293cc09521a949de6f5851d1bd148360278051241949d60648d9ea4e718bc70152719b56337609f8e0699a316146684c6b86f2034c0564b598a6e2d6466e82f118d62d6e2bf8c6896b316242c08c6705e2336a5abc5350a6e2d5c5ad858516b149be9378e7906723a2a897d271225e3892934c143027636ea686c0db24d134060678b698112029212bc5350a6e343412b8d0096c72da45b15271840207ec708526f86820cf47395103833e440a936c43107320c32935ce8b0a3a3a42934c0910179499e9338e4903ee38d2933c20503f6389a932d2631c0e144470152638a2a144c74252619b7614746dc525f81ce447a92ec5cd0f0e0ada684ce891a0f18bc7234cfd8a6a14dc67e8d090b12341a66ec5350a6e338466accd50afe337292dcc37186616046184b698afe2da292cce5b0d723a3a92bd0910ed149567298e4f06f235f2929cde11bba09bc6d452518a7e37fa927c04b008e3732926cdf90a32396a925c6590cc614dc29c832708bd48e69248e0b2472381a924d2490a3a146c74752499d12146474252478b9612a2922c5350a76490e10681c8a2c317dc1789160a4830f0c1788e72a47f37fc2098e06a47b14d429c8425061548ee1c6834d061148e628b8e02a44f00f491352378afe48d67128dbf04de3972919c2e707d10be6032879905f10b7670a853f1c9d037e06f82dca2ef45dc12a523181be0f8a917c50718fd48b633e853f04e542be373910f215d48ae6fc8df104de36aa913c0f301264352911c5350a6e)) (q (ReplayFast.packedGroup 6 0x98457d4773a48e0ae2157c2af0ee62fdc98f93a50d224e9c1f88671097e1ff298fd3f517ef09949d24773855e1a445fb86f526824fdc9ff931f0ee60fc433887fca63f1bd425f87739a7e2d4c9fe829f07e21a44338931f0ee620340e792dd26be15f49a18d3aa7ff0fc43388c0317fe12fc2f786e31042474c97d8bfca7fb14bc9fdd2fb1a754fe62348e66a7ef4d049facd1d17e64e5c535440b8ce216242055397842a47cc87a82b08abb16242ae856ea68309949cb42af97ee0c7c5d38b9916ea0abc5d484fb17110abe1f884bf063e19c437a8ba30bde1b8c410881b25f62e848e9831f1712192c385835f0c1a4d0415787ea9ef70d6c7bd51ff8d9e1ffc400882b104247fa7abc2bd04ca053c7ab53f38b0a158a8fec67107de47f29f8c2c10fb544ce2f6824b23aa44cc8a953ef84c209da9f6c2cd0f054fae0a684b2a4af098410a81b9056e495c13b53e9858a1692904c2c30c32085c90453e78bd209129f2c2b727c742443eb53e1a35a177440f53cb8c360d6c3f5431fa7960c7c9de50d389aa434a9efc601211d07860f08292a7bb199c9a8836b096547fe8ff86e2a7b70bf417153d98ce211c415286bea623425c98884aaa7af055c1b684b2a7a7078412153cba79619c434593d3260a4f562838bd4a7a7141c58e53cb863e301433893cb063e2d5436f881b14fe42449e8c261042a16949e7c18d056d4f2e18f86b5080e4f2c24c8cfb16aa098436793cf10424f429e7c68f08d20fbc33887b5268e20044028d3d1cce15f416081b115c54f2e18f84c918ba4f3c9e583fd234205345aa8261056e43ec41293d1a10e29fa9e7c21514fd15ae308856aa28308542fe9140a7970c7c6445305858a09842dd9305092534c62c48d3098ff0d9c40f431f863e34dc37a8c7f27334bec9cc4c7fa5f61b3c37a933f279e17bc9cf93cb1046208440d87e50f6e1ad420384990ce231fc9cd83ef08d21a3c130880123a6399c1608adaa797124c8f98a1698ff31fc5308cf50c1a08543468585259e18c41d38562a7931ed4338868d0b0a474c20486ba9a6f0ff48d685dd276d345e5fe858503bd33b613091bb09250c7e18f92fb0dea2fdc9cc8d170bde4e7c6768261167e2c7427a8b3499db19c467683f1097e1b8c41091d31a6e33d29cccd3f193633e47548d3a9a6f13d464a4d1797fe2d3c1308d3699db29ac6768d1723e64e0c4104d379a320fc469b530ba122473269bc67114f234dc8f991d310410c7e99f93c90dea1aac18f8bf70ce24c2c9e785ef27960fc425f86e31042206c149939904ba474c5fe9091042e0b0415853cb97e62b449e68b3ea7931bd499f81cf25f619c498593c9097e4f3c2f786e31046206c3f2909126ce4f2c5fe53cf94f22ffc5a78add0bfa4f3616090bca617347453e8c0316a634fc64d8ae11a7609842f9814f06be14bc98553c994d64f2459f87b1210d4f2e9e59367056a2b6a9e5c2b515b946f610a82c1049646f29e4cd1926ce345a15ac2c105694f1e62d8c9b077634fa9e1d3c316254f162649156a6a309a49a853c3969e0eec58e53c18d5219a29dfc21526194ef66a393bb8a0e326a9dcc50718394ede255816509654ed61fe84b2a76718948d6464f8da2193a9d8c6190f05101686e8405096148be282922ea75f182c2f792fca75b16242b7840f0d7515462a8881aa7571e149d5464fa416193c40090fb275720b43a1520b8b92482a644d3ab0a0e13fc64453ab9a3e13f464e52f5a5ea1f6a9d4c16107414e9e24b8d46a74b2fcc27f8c04a7470d3c25153a186ce135440f539f97d22f547548bfca73b1034410539b966a140c58e539995a213f455c539797e613f45ea535986ce13548d090dd080b100c20293590bd547ae03a8041007601bc94091eaa72b1f949b346378d2218da9c9c6210ae547f634791fd10094e46020803f0ab54e3e3548458a66b0fbc99a538d86ce0e829c5c8210f6a4ca29c4c59b0361474e29791d2a70f1b7c3b7c76f10490f5e1d083d707454e162f08668a70719dc367938187de4d1a9bfc3b70a514df624286a3240143f613490fd03c2069c2ee8242a6f7111c40053798e9a1eb29bbc03b007a05b2990c4bf26414dd6340931c892b195424a5373950215fc54253718d4215ca156c70b0bde1b3c25f934106be0ab4967440b8d76102c2b7536f80a2014c2bd51fb8d2247ea9b6d36926d7208436f534187e24d029b4c69104be10329b3c6090b0a1a342b253658d5220c29b1c0e702154d8601a803908354d7e2c2868d0d794d763028556a68f14bc9a3535b84d243f29acc21d043600ba8aed15d0a894cc633d85f12662205a315c2f10cf614b41ae84bd0be244943d385cd102e18ac1bf535788264012362c6c523b94d561fe8668a3bb12f48ee5353805a0bf498e535184d600ba402c67110094ca63389328a69f18349a64ec9a0de0de476448058d1e20129a6c3bb0c614d2e2b785a18b4218c2976d2ed1ea94d263c284a90b8e20029a3c69910014d1608d8462a68718843538574a66b11a420c4f578daa1f2c3e7880121f6172415c440d8ce210327aac4bd26693d4e7aa8f531ead4d061af84a8a67f18942d8533d86e618d2785c17f1e150f5e1eb830a98cb17c42f68c64a67700ac0ac50e78202056284ec603213941261ad83849f633e8c0c38f709ef717fc2e64f799ef2) (ReplayFast.packedGroup 6 0x13148f846218b0a4f243fb8630847b10248fd86a90ce21a441329211055a11b49d58719168617bc37188231042206c3b187750f6a4244414857d0b0a4ecc5a086210aea073c9fc82bb042e183c11e87d4a7f346ec4ff4b438ce24844156846d27561c6420491fb16854fae8bd8828a7574844156840923f613c464852118dee1022854c6d70d5219a423190a9029248428fdd1fb096e47c637b82ac9f6f3edc4144f5796921c66348829f23e21afa204c2bf08123d5c69782bf0e313d5e37f82ad0d2219c41f88f56a3f70fc489bc6710d221dca38cd13727d5102615f8719081234bc69485ef0ce217249864409857e1c6469786710d2209948fd93f908124fac41087b527554fe633886d50e2e206c9f5d1f314e54eae35f829f169147ee15f87191a5e34a42f786710dc644de40d9091237e29ca38cc6710d220fc438c82ad1eaf12dc3b9c2bd0ee51c661f88671057e1a4413286d50e3212d426d93ab0e32136c1f88671057e1a44639814f1eae3d5272cc265226d1c6615f93eb0e320fc433882bd23f51c661f88671057e1a4413286d51ace2dc4546829f042a17cc659860d06be396438c53f7a1220ada743ce8d0a4e3a1c1dd8cb2a7eb0a7c5b853eb897e4e9a9d5d3ab275b1b8c8ab85ef18dd4eae410881b10021c2c2e3814f26414e9e27e8cb29ac717c46b153a5a2421b8a9cfccb908d632d216cc2d906114e662358cb6a72b0ef431a53838be2291a9bfc6171ef54da61ad8c90a6cb12ec2638a3a8a3f05bc28f534b89a64a729a4c049008e0a32572c24b15c94d0e21b843b091a0c2296ec67325b9129e32484a7223b1b5410a85f30b991d96337876496470ef41e18c1e8e9f0f0c586464f823a299a221c2e508750afe2798443057e1d3a230c45d0d5a42ca221c6910cda47f215fc6730d220afc132864f27561ed43ba876b08c20a7c96e82750d7e0a24072834308864472230c67108c24d0c3a7ca1d042a1d3c30b8b22a6871a448fec265057e16ec36e91fd23fd187635686230ae915de30e8576a683141c64853358a0e3232999c6bb0c6211949bf520b815e0da41d050d78c0a435c905802ea2271a4414f825f22254c7e356845ca4170bf41cd51d9853e4762205c7b50ce214b420551ff8b764bf28fec81b0b8a4244866440b8816200239cc6230e7147ae13282b8a3d319c49d6477384ca1b4c0a78f5726921dca158d1a1056146ee8df91a1a1ea1b8a2a8d1ff0b7a170c2a886e2a2274ccc99450898d9e19c414f8493261a20842e493689d5317bc36786710dc62a7c4118821224a1ed42054e678b124d2a68bc60b222533d624e92f097ef1dac1394ba78c0647aa5d0d3250af52e6633893349713173c5c44b918bde1b8a5c4c29107460d341f44a9f8a5a46ec8ce4855808200ec1d147fda3d22082230c29f057e099434586d52756482c9b443b1842a1d3a18fc3bb17a90abe0a492ea855b0c7c33882af08c20ec43fe8855174e2e6425f86f5174617bc371881b25f62e841568b8890ab0abc15e846087630c7c1d88855057a2e9c5c8868f0dea2e8c54f831f263d21561d8831f10aa2e445d4850117112a7e8f98a2690ab0ec415f8d4719f60afc42a91f314fd215615f88210f6a4ca414f8b5487630c7c1d882bd174d0ec618f86710ffa4ecc8d693e10dea181c31084b507622e8c54f8ba10bde161437181df104608c49ca43b185762b7456d85ef0dc6208c41087e50f6a0ec23fec31f0d370af41628ba888c3118437a8c0308c21a6c5f9831f16ea1b3c9a093fe8d370c7c5ba86710d361bd45ff92fb273d1a6e9d991ad27c21bd45538621096a2ffc5fe85ef0b0a1b8c3d8869a8c6f0b2c5ba4461980a0c7c5ba82cb055d0ec69af827b26cd0abe18f83b116ea1a4460186cf0ce21ad420382af09322fa41f784691cce2c2414f863721110abe1d88c03055e19c45188461076230146018a310bfa0c7c5ba86910ce22f5430b92fc88c31bd49d991ad27c22ffc55386070c4212d41258d1687cf0d541f143b1855e0f9c1d893bc87cf0abc1d88bf70d221ff49cb8cf507ce1ad420384990ce229849fc885487cf1ad41d887010ffa2fdc230861d0a6e4e5c348867114fe0f9c8ab881b20ea1e0c30b8a4c99eb1ad415783b10e021ff45fb84610c3a14dc9cb84c919ea1ad420384990d221b5436c867114c228f41f78469213a399c10888010f0a0ae40a692f099eb187429b83e787fa1b6453f8a3d149a468484e8617029a08441f344618ce21a449cb8ea908c233d442aca7f14c20fbc8ff44618ce24e5c75483fd14fe29dc23088549d534e5c33884c91d521b5453f8a7710aa298487183ed268e20b2754c3fd10ab1b6453f885510a229dc51e861121c64684415814d02ae055484183e70faa43541088a010c3e42721d8cbf70ffa1bd47548d3f2686135462d85f127f61a4436a852f0b0a47f467c83fd276646b457085dd1936085c0e883b127d61f529a1d3e127313aa69cb8ea90ce229e42f786e3104620843f2934325f629da9a1c58527061a6c53093b314013aa697d84b5099229dc53c8a3d149a0d9c754881f14c12fde5fb87fd863e09943fe531f904620843f287b5263e4bec5d0531f863e19c42c28609100a158c35d8b91062211949b2524797d213d45ea4cf58d6a101c24c852f1cce11a467a4bf7863e2e9c9cb8a268ffb)))) (q (q (ReplayFast.packedGroup 6 0x421629b85350b690aee15d8d458bfa29ea15dcd4522620aea3d5d1250b790aee6a282bb1a8a3004320821514f519063d592f70c82421297bc7830c7a1eaa898c2c5180139662f786dc9933190415b42bb8c2e326211cc2bb1cb207448988238a5e713f464c525d812600ba69cc6d926a916ee2dd91ff25e61b725d2c625057a16c45d24cf7a76633dc36a83ed08064d1c69c9303057a2e92754c57b1d5215d287ad0f5056d163e177858f0a8120463478810a37718348dd521789e232b21e2c68d098a0f128f4d1e907353f363468fcca423180c1ec84cd86ce13341cd51e982d60e7a8e4d1c90d4d47862718caca3ab13c4649517ba2f641c22c8c591054d472689086daa37716249a651378452034411245918b2207fc98b513588da0ab2889c6550ca21162874c141033643a41534ccd84a6094494447d1842a1f42110c5cb0441203e25d84bf1999106e1f882f1097a106a133c0e704ce203a362c2f10d8a1c62146c28d06224d12881c4671a2143e60a6908aa18315fc3fc509d829e3a1a844c69723f93ede41187e50d1a195c32892f70ac93d5e30c93ec9d530d2c10685b89d1b17bc2274e879eaa430436d4e838cae194498d4e55a2f61b6a670c68d0bde16147f447b18bde4d9c3d886e299b718343078ac299a7334c670858119b533566688cd49c1316142bf8d52844308841c24dd38d1647a25fec34906512f5e35186cc96732ce45fe84f117ad33d68b88203040a1af2632c0230251303607c809502b12fde08b843496731bdc59c8c0c974f13043704b398a0e2f5a59bc6850aa92a7e0fa9102940704b409386a301f5205e35382f10d891cd61b38734902b0cd490b480ba38e06e45fb88208fff4c5c890919c8f9f1edc3c347cb81ca1c523ddc35d0b991e6633d91c88ee718149a947718db2427239ad081174d1c6633d91e08ad71a4c2b546db8cee4f12353c67b102d193e2f78c648b9309a498745bd8bf24752031c04900c514ce03c85b88a6317e48ea81b92269147e1a983e288331a9c9c942f58f961f3c40090fb0b920ada046c2f50dee0ab427682a1055a1314236808d0ce21a441328b3b057a0a7c35f880d1016420c3b885a50c9e0a2217ac2a1057e099428f84c5055a1bfc29882f508324fe217ac2bf05ea2daa298c08d057e343c59e85ef2111106614f938b25890bd615e811d22250ae603f925c8543106417a82a107de0ae404686710d221bdc37a82ad167217bc37188210f6a20a42c292fb166d106617a82a10c9219c436a829f26d90bd636d82ad011a0a841f784f119090a8634885330ce21dcc3dd85bd0dc6208436a8265153e1e8c20c841705420ae437b84ed05590a8634886710b7a1b8c41087b50d761afc150833d10361c2c29885c70e320ae404684070d6a1bdc37a82ad09323a3459c82f506de0f0c1f08e8285eb0bd4587879909aa1cd4599810b02a24c823ddc6710ee61a4436a826510024daa3b9c08d0ce2101c35a85330db60ab424c84ed0d22099436a8b3b053e1afc4068e550ffd1b6e37b82b88a670ae423691f086431eec1c242b9a7f648440468671057e0ae419093ad1042206c84885330ce21a4413286d51002172487c4321811a0afc19083ef1a290c8615c8321099e023415f8d1508d2359c6398e870ce20afc34882650daa1ffc40693f526510ae619084cf011a19c415f827919ea147c15c853387de343c2f791bb14d10ae6338869104ca1b5436f88211036200484885c91c12374c13282bd02de0ae228fc08d057e345415e811d22262dc2190c67106420afc046851f226e33cc2348f568a3f0fc41f78cf2864319c415f86911a5e0fc43b9423d8c1a32ca046c23d0642023425a881f06ce1bdc15684c3098a468a046c3210dea02321e2d3ab2339023619092fb0ce2147c40a82ad08da1c64190823d0d22099436d85ef1d52113c41087b510521afc2ca85930b0a0a8435491c307fa4f5c86982bd0bde113c40d909110421dd43d182650daa4e5c9a48a03042e183c3ea814d276a030c1f083590fd6192429885330832105c9b080e702161cac39887030f2e43ac04682f5078a367236dc815055a147c338846d0e321b6a40ac6f706411b6e2788b1e8a3f0c8437a83210d52470c33886910dee0ab423693fd27fe0f0c2f88fb725f61a441328b6515d20a7c15d86bf101a202c40a90830ee21b6c3ea851f05114ffe11e83fd21a6468a9fec4f11955468e2788c2686434ff419086ff055a1314236867123454ff619093fb8dfe0ab42368671057e09948d1871927f3287c15e9396a3470afc3488b71151a0a7c15e91a30b494fae2fe91baa793166c2ab53ab8b024faa8d4c07b23514b461dc92d0a5db130c63943218642484635a8700a3f713c46514e6b89e232ca3a0c7b7168518862c487650e822d0a190c2bd047a440426780f7029a4844338826523f608f488083fd099e207c07b814d02aa0d649088671057e1a4413286d504f231cc6598b710be218341dd829f1cd618846b086ad0642119494286bf08c6204c40583110f021dc41da819105110c86356852908b21174190812724bb01dc1f24e6b899e207c07b814d06b22a3410a8e6b24b9484633882bf04ca359c63782bd0bf646327dbc6090b0a3eda8fdc5ef23192d0e30683bd0c612d06304863088130854976423d88121bd4204823d2756) (q (ReplayFast.packedGroup 6 0x1aec2a0846513c147ee0b484329b67385c725826f1b65472632c86530c721b3212dc20301aa096a246c2090df612328bfce290ac239421c8c3910611424e73f851b1cf5350e29b853908aa0ca2651c4c5098e30ea246c48d04121bfc29a91fb1a69123e216910c891b14dc4ea920d091a082432c86630cca14ec29c86530dfe328c2c082bb091e350a651c5371a7a13c465349d593ae16044f6448d841214d46ab85371ac2160437d8d68854f49446f842098a6a14dc10482a7091a1de69918d56891b1de424682a70cb2199429a8293038e113c71247798cb2199414993bf24f2488c29b85350b5e483415382090bc2198c2e8865304161b2c37e85b321de355c6a383550ef210e4675924123d231ca3bcd0bb2126051a246c2a716e1113e6ab81b915190a9e10482790a7614e4906848d089e328c4ea8e5d1b7e04f488d92351c4a07fc15383970ef2038c07391070e5a43546f781112442024c04a8b491616362c6d2909d2581446e29a853b0395275610485350a763c3c0e589d49e1f14d429b93f493ab082424682790a6a19e472c922b22fe206c84889d51816276613085a5042a05cc15b49d59e1e1ad429b857f0b1616340dc89d513b23854709814101aa1df2651c5350a6e00fc45389c7246e275a227c5370a6a16bc24686630a72194c365844f087247b42d4444f889e49e432c85d90bc61994149820b20ee02fc122444f8a7214d495885370b5e1bf42be82090bde113c33c8e59104644943db911b0b7a34d45a18ca2a23729fc5a18a54889f17bc2f085350ba214dc5af8b6716aa2cc48e48609089e2c5c41180af073e431e3db90c6891b12349fd448fa4424d4a246d3ad007a483408a90d5223614d45af8209091e3c3c3808d551cba142426c82a5091a3832247c535007a483432990b9091e10a423f8d3524e634142708d22a75b196433293aca237196433293fb22364eb69df81470526424e93c85370a6a16bc01e81170cc6082c2d9909b2125446e01e920d27f6045486a93ad1cba446c380850909b238340a0848d891a02141b780af1b16033c38ec71d014d12360a085090a6a14ec29c848d061202041978345069a07247408e8b1c4a012c06b93ff806e07fc3e1448d9d26198c29b85390ca610cc73c847b091a149c1948e8b1d020ddc1d48c28a23700f4906811521aa194c85c848f085210b49398e93261e4ffc25d911aa7ff347c2638c52a61f17842e8930ea75b00f490693fb041214dc78793ad0afe123c214847f1a7a49cc68584e11a4d4fee32c866521760a52939c53b0a7249ca9fcc26f1c414fd65af857f16cd4e969d28540a7db035487453c58c12183465353bf8cb2199414a53ad8412194c2be90b91e1d4eae73d8e7106f2360a4f0c2e513c14e4e1308272a71736bc2098e3a9a0f341c7495373841641da93cc5350a6e01ec03c85b29e1f14dc7875273a44243728bfc5350a6e4dca886c34f2591412e0ae811502ce4562787cf0f0b1215fc6af4f0f8a6a14dc8258d54891f1964329848f0d9934266848e929ab738349398df49a1f388c29f8e7695d7178433185350ba214e4329834d069e0e8421b830c93c310cc0b48438821b001c08642098a6e14d410485af0d6a27844f282790cb21994149820b0d961bf42d98d41065e0d549318e071bea37e4701814504063c3a4f3c1b9150d082688682090a6a35444f389e30a6e356c32c8665052a343c56f858115d63832687c6fd091235042768d0ea21b14d46a889e713c614dc6ad86590cca194c3668adf0b02383414a8aeb9cda05f40b98da51bde0b7607c92788413279c4f186590bb2199429d853904120b7483b82950292020c05d802f024a159e65685031a1d0b7632c8665052508260f984650a6a35444f089e50a6e356c13c86590cca14e414a8293039e07741048aeb0c2a45fc56f86fd1a82359c2fa86752276208c89287e50ace160c886819905ba4b2491e830908fe396c88884bb21da34a2886c5351aa237c429f8dff259210b49158b6a833305040cc45679cba383472485410ace050406a910ca2ff1a34337858122fe15929c2caeb0582303a9b6d1a926d70d4c1f45133842644ca9aacb6f151616f46aa52e5855a29ea94ec02d03ca0c9a8e0c2ad12ad42369a8908ca2af17ec336858514b6455a670c66d19c143e635483fd219b013c0298462a19324ec49c802e9acb097c14f840c97b314142838c808cbb1974864482f89964a72416cd65181e141c5ec456b8d6209a4334428d8d26074487282c9105e20b43f28775051a15aa6b2c6f717b213c45ff47e18d4a1f826a2c0f1238121562f485d710a9350e27384f31a59346e9da8ca98bba46b256fcca909e22b7a67bc82b210620b43b5882f0eb644942fc821504c219f40dc85bd219a0894139913704ee151419e8205227d1ca603287130f261ca4972831895bf2b7c53d42398c2a08e262cc2150586300630c8640974b13048ab4b518b92152c2ba4adf8dee35942838ca894f7350c6a28b511a860aec9798d1b174a135460082610cf2124c9e6882110362b7c8488a7b042a169415b8cf721f12e966a18c0118b217ec5a884931036424415d93cd15be2e942d28a7aa6a71b649c284b2a69b09849cb53498bfa4efa9a2c24b1ac54c3e05783a2a5ef14b42fa90d922751c3638682b6a26315143c688212275) (ReplayFast.packedGroup 6 0x7246f78deb01c6377409f841104021c525e5c6630a6a14e4329830d06120d3c21b4bb79bb2058425a80cd076e178429a85d10a720e846ba8309010e0dec053834f0e4a381c3d0851707992ed60c48dfa975f14dc85943918a6a14e41a68390919739fc2268dd4918f19d42fa93a4801b013c07c800c900f1b2c2d7411f8cc614d429c865306a212349584003800636d46a6811f1bcd1d561a48d428e8b31440a78bca8e6f1964331804f00a6117a395ca4726ca28f22c8d2031a76337c25b8d248acb01348e2432f82960d4c25043298c7216ba08fc0f31b3205fc6ff40f3809a03ca001c003175e393a001c8cb1c9e04f40018dcb01ca2edc085880701ca011c7398e4f027a00d429b85390e561cc439b90eb065e49bc1998e71065210fc08f8279050237347164003919639cc727813d006a013c2b28d950e621d540018d99008a1c3c883911b1c3209bc945810b1bce038c0068d8125821644463400d8a7614e401d925c800714d429d8bb51b2a1cc471d88cb1ce61d542b2804f1c9e04f401a826f2516042c6f38003001a0b74387803b0e8a360411181ba9b2b232c40388cb1ce61594727813d006a19642ec85d10ca643ac0258e711b2a0d241a58e751cf21b3435c8e3b0c7618bc56f4d95806a232c73985651c9e04f4875804b264639c22b2c32f067e0ccc2b28e749197232c6f38d4d82ea37fa5dbce4f0a6a14ec5db48cb919637fa5dbc26f176b072c70c4baf840638ea465ce5f02fa232a5cbc205037d232e9708d98918f059473b48079ce61d5606b8dfe8acb350c738452b819203546ca41d1807a4d520ccc5810afe2b7a0c1c18302de05c46c740ef81de07440cc82c7057a2ab49f1853716722c2c29a8755146a15940dc829f217a14aa3aac2bd18151d1e11187468ad318cc8688e5885070a0c6e44565946a14d4605853b03963534585452b9c2a389413d8dcd1c2106660cc80ef0a6e2ed446388cb0a6a2ebc29d8bbd0cea14ac5db86fb177616043468e5d1c9215940e781f1045644ec70688231042050406a87e50f6a33d42b483350d7514ae0778bbd033214dc5da88c7119614d45d786590ca615fc72e8e490406159484c852b0eaa1a3434c8bbb172e3834366847f01aa201c2478b8f05de39e22b2c1991c92074407785d90bc6090c71a8231154514ae0778537176a182429a8baf0afe073c2b2852b0fc5066607781991779150629a85370dfa1bfc2d7419981de14d45d786750bea17640e885e31b9a090c5518537176a18542be913b1046208489287e50f6e1ed498b854103321bfc37d863917522eec34686bb0aca08c4720851d1be906660778537176a18546e6857d118e232c0e88535176e16bc31986310d6a1bf40fe823106722ea471481991be51d56077923515fd0746077853703a22ed429a8baf0eaa1bec5db857f1cda03bc29b81d1176a1d5437d8bb70c1214d45d7857f0dfa2ea45de86cb0bea44ec6fd8e69218e208a3aac0ef0a6a07445d78bbd0cea14dc5da8bbb0b021a346ef85af0dfe18e45d4913b1bf63994410851d0ea9377e077853703a22ed429a8baf0b0239b26bfce2b1c4d160e088804b066e46aa0e8cd7f1bbe074407793f51c9638e46f18e17201e00dc6fd814101aa14d429b8b6716be22a42c153f581de4f8e2ec85e30a6e426412141839b82060c6c850bd982615fc9f140f3807a14ec29c809501e600ba6f1c5d90bc6090c6e68e6c9aff074429a853b039642f471c8db31c2e403c0b3815d1afe378c11180890e8d42f673685e30bb2377c0778dcd04853c3e10a82b09bbf446c0e885351536377c70b4e2b8502371a6efcddf15cd373629b853b041607b22c1cf0f0b0645c26e2cdc51bae15846e64d4d837238520e8c5370a7603bc11581f11a9a07447154d4d9a9a14dc59c4d4d8a6e14ec077822b03e238ac29a853703a235346b085f5217a2d9a9f1c6fb181d4eb69d68e00a3eb47d41a183411d0947d68fa8e90a77f0cdc19a8e90a47714d429c923aa75b37cc2b08e0ca71747b418452cb8bea19d4965919ca6ab412c85d53238a6e14e419352519ce214fc70d5241a1ba12e291fcd811b0e104c6b75237a47e36aa8bdc2a71c1942969c58e4493cf35444f38b6a9bbf06e45044b83970630ec638808d17991e762de93e30b49184e70f8d7706f238622c8cd8106f639ca295c70722751236852830888e714d429c92c9061a136c575444f9bae05bc6f743f59aea37d41118df0878b45ec35e43179bba377c1118d7285ab0d5c842420980f601e484240ef891a0f142c8844f0cf21b3c10486590cca14ac29a85370526073c37d86ff210e208c410881b224a1f943da90910b7a4d546a68c0b1a6a20443468261042a20a42b488010aca1aec15b82d501de184c239831709ce1e741fa444f8b220f1488d848d0a6a355c22785bd1be21f5c84889d9182916465b883c5091a1642911ce471c46088c6c44b6f9c6e38541118d7c8eef07fc1018e128b2308242c886ff16a9164633286590526073c29a8b5f0cea14dc5b385fd041209e437d913b0b222dba1e2c3c5143d164641188210d1a44943f287b50d761af42a085690aca204423981450b220b4430987770f360c5a4f0c2e508710f165468679091a082429a8a810bea14dc54286630ca61bec37f913b151629fc4118821078a1a3489287b514ba))) (q (q (ReplayFast.packedGroup 6 0x35ca22fc257249e36946d08da31b2635b46c78d9b0686050c28c8201019e113e22590b68603012c0248e2e81e32edc73f405b80060a5c08f805b01e10a5e040806b01c5047e29a853b039103c603180db050647d4924800301e236946cb8d93040e00dc3e1804b0086366c1a280e281e303c403180db050647d492480030bc214d42e88539008a047c14b83011bd637bc6ee8207006e43ac3e2816725b20e8442d430182ba03c214bc0451ca6396c72e8de11c2a08040ad80370e1e35f488392c28507050c13ec1411cad095e01b80331aed047e0b88062821f07cc83b912e81e3018c06d91f50006198c29a85d10a76194c5e5843724164b2404081c901e201140b8810f1bda337c6d4410f8ba2000c5e585e1275103c63298663086e19643668da51b42368c6cb8d8d1b26104435c826f1659036e06b927480b7000c02680e300b6483c575409199921604663405b8006178429a85d10a72016c18681670741021e32c86650a6e14ec048405b81e6000c02680e301022ebc03186590cca14dc29d805b010e024614a81ec810f14ec040853503924924897844f0bb2174431d86590cca0a5c331845f0ca61b348fa8535010e024412b8cfd0b022e4a048c6590cca0a5c32986cd0a6a14dc06d8adf176215fc5d540878cb2194c3668087249e198c22f85370122043c0a08d7f01e20a7c06a89cd0f85044e748927d1d01043e71482831c9503c63c88dc5089609f473040db81b603c435c8e5108963722078c16f1ba10246043825719fa0a7c8bf405b81e6013429c853b0006010408a802f0122021407180810602101c5d792731a8a051c21f82790a7614d40e486590ca61b348fa80632492176433285d10a6e0a4c0f5863b0456016c089811f021e03c40cc8a3f18962f1c0a78316823f196432986cd24b2341c56f41139b0a390470f82050e8d043e06b837b1b06361c6be8d770096051410386b9006e1df2078c5350a6e319c634858918bd016e7488e491b16389402d874681c7010433185350ba214e432992c9061210dc905811521a9036e6f58def0d723782055c25719fa16142c08cfe810f14dc5ab871b033216245b04063810e000c33185350a72194c6c880ab2562018c06d923b194210da06dc003010e36440318dab1bf214d429c80ab06a24ac42be86630ca6036c84286cb023e10dc5b184b501c649146f840e38a6a09bc50e88c71431036e6fc8df50406380c06c8dab027a00d429c85352562101c1a88309009a01042f085d10a76082c1068df31be248ac02480db1c0e48f41d08091005e038c08787310e6643ac94390a30502350c6e040db809237d406c8dab006a119419f811f16c62a7a031c5350a7202ac1a883092562013402085e10ba214ec24784311c0e11e470183a1067e036c048802f01e2044c6e090ef248a04e40f9820b1be237e46f98df5006e0a040cf80d900c511e629c85350156123c703835106120dbc29b83910c7242cc6ba85b31c0237e46fa8b6303e6012c19a81451b0102ae23c834d25920e4491d911b0cc6194c1fa80ab194a10da055c39122360fd4706848f015637e223cc479091e3654703485b880e0c3223cce0308f235d40698dab1c1a0d0488d8df1040200dc02680410bb217446ad863b07ea216c66882dd1b8204cc29a85390172200c203836f0619334642d8d751b5637645b4871f02da1c4c91e8cdc88f336ac23c813d1bf111e670184790a2f03646fa448d8cc619940b0810288f3123402685390a760104048802f01c636ac7068e030682446c6f882010a6a11e428b830c88f3383488d8df1040200dc7018341091a43ac3e287130f5e013429c853b0082024401780e31b560dbc1cc8479221a145e203871488f3382c6d583410cc614d429b86531c0e10dc28b841107aa334423c448d8cc614d429c86530096011c7008dc1068a48546a1848c9b2b37e470686590ca6119435c86cd0bb217446ad863b15bd36060688802815714d429c834d06120dbc9648407072235d491d8e0b0cc6194c703843701e6376404480ab0e3e442428592d89ad71c843e24ca5891e14d429c830906de4b242038d75008232943988721015a03446fa4ca59b5601340af8dc105ba05b2650c391069a2d8c6ba8df501a214d429c830906de4b24203848f1b5637e409e80ad0e3e1cbc088924524552d8e29a853b24860fd238dc53716c62d5a043c0030e36021a5dac5ed1ccd1f2e74583ab1d011e4e2fc91488e4f13bc857471b8a6e42cc1d98e00810f000c29b808721663802074d0b31cf5021e00180e9010d02e609987ca810f14d429c8e03069a0e441848d7506de00cc04380c7014e1c7c38d8727017208ac3c993731be608cc6fa4793808a383419b87931c0e123c6d58df9027a081c3894793808a1e4a074c003176a382c6a680e9247a383470380cd008a14d429c830d06de0e646ba8033010e029c38f8793a5b637e2074c003176a382c6a68e0d247a381c32c85350ca603a46fc86cd0d723282074c003176a382c2188dab080e48f46a68e0d1c0e35ac06680450cb214dc32980e9194a16043668cae81d304fc01a83330cea4674965882104024a34032800f01d603a43c98319268e4a9a6a6c5350a720d449588d3b89ba0c225dbce8f089637525dac33300062ed45db4cdf808214d429d853900da02041a8834f005e) (ReplayFast.packedGroup 6 0x18c02f813b0006016c886840704aa02e46f7800d1bad0a5e001805b069e018c7408d43052d0c0612c806300be04ec01a800300b64434203834f0a6a14dc365854d0b6a07cc10590b306020e64397871307560ccc729929f1c3d0eae02f800300b644342038e1b253e39421ccc73d04b2018c186c05f0276066a12cc06301ae035472040e381aa066a02fc0030a6e42cc001805b247a123c5e5836f00c636bc06a8db701c636e41998dbd0a360c341ea87a10e7e1ecc3b385d10bc20e840cd805f026a09646d3822b001a36a40b88d0d1b190c36001805b091e36bc29a85370c5218bc4038dbe81c7018c001805b091e36bc06a923d17960dbc29a853b072235bc1868dbf1b620504071819b0e76441c0568223248636b2071c00300b6123c91e8bcb01c60d3c284921a861b000c02d848f1b62000c02d848f1b5e08141c88d6f0066018c91e80d517960dbc0a081bf0e3e4b049548d8d25c236a214bc17b1bad0a0e5d7800284af033c2b691df25510746287806282c7143c744415b9b3e05dc6e7410b822202ee39692a080b7016c0018d4d0006016c91d91f500c614d429c8283021602ec0ad8e911d16362c93580d724da0e646df830d061200d420383451d02012c85b870f02261cb4006856d1bdd056e001805b021602ec0318283247647d429a853902b6101c21881631cae394c6be8db10a3a035c1cc803506120d14728804b216e1c3c225872d1b9215b40068de082c7016c001815b0862101c08580bb0cb2194c3668063050648ec8fa84d903a2095c7428dbb1b0e035c0b1871501ce37aa12bc6b914f614740b58d8483a3000c29a85390cc6056c329805b086247b41848345247619643668063009639f473d851d03a10956073871482b7000c02d810b0176196432986cd00c648ec29a8539061a0e646c38d851afa1ae428e84db14f5042e29a853b03e6042c103820103923852085c1f30a6a14ec72e81ff01e7072471240bb8216018c06782830006016c91d91f5017603cc2038431252236fa079c063019e00cc0018535242a4ae474040bb8006016c91d80bb0216018c0678033050647d40ad92b91ca102ee0858063019e00cc32c86530d9a0a0c001805b0a6a14e407981d11b7610c4186921506de39f40df871f0175074635c8a7b000614d429c81d109b60c32079c10b00c6028432c86530d9a0a0c001805b247647d4082815b01e61ae453d847303a3136453d40f381e639f20adc5350a720d1469d92148217018c001805b2476498a079c20700c6033c01980030a6a14ec02581bf0e1e1c7c39680f3080e4a7c0e58e2081e700cc387872d0a6a14ec29c92c9061a02041b780a7000e042c0e493f881b714d429b80db2109038e1ee927881b747242d940bb814e4b040448da101e637aa05ac1471b9d025e29a85370b1216144db405b80c6000c02086630a6a14dc29c865300b60d449588309080e10dc08b836f248a025c1c8815b01620a5c07190850b66426c027804d0086014435a86290e66036c05a8e851c4239f46d08e31066600dc1d583ce816b1fec6f4816f1b9d025e02d86630a72000c29a92b1248a194c21b8115022e018c12b885b012e02ec7228e471c26050c28c81d11b9a02d40fa8e26816b0d4472285390a6a4ac420385371b9a049c713924b1b8e012440480b51c79074600183510a6a14e4184806310b64ac408a836f008214ec906802f010a1c7205dc09700c6016c00183510ba214d429c83090bc20e8442d8663256249143298437022a0dbc08b80410a76043c05d804f024e00bc04280a70e3e1c8c883877b0ece1cec1418279248a074431c82790a6a14dc2d786b503360aa492641d18a6a14dc71082231cae096c15486290d6a16ba05dc00300b60d4429a853906124ac4922810f012e018c42d825706de101c29b924b0e66202405d8dd11c42088c05687230ece395c12d82550c5205dc0b7822b24f236848be8dea821f1ddc0fe8e148177493c05d82231c46370c70d8519016902ee9278803015a0cd48838e7f0e7614640cd409780c6016c6c38d890a32025a05ac335089d025e6bd92451aee07f412b80630286000c42d85372166360c02583350f85016e031800300b60e4442d80630506000c020805b0722198c329834d259210dc08b81150176049c05a85390a76013c01780850a6a0c241b7840700c6025c0798da51b42368c6b6814706861464053843f1ad611d204bc0030082013c1a686630ca64b2421b83910cb219948ac80dd225a025c14940b58006016c1a692c90cc6194c21b80bb009e02d40e840bb8006016c1a692c90cc6194c21b8115022e14d429d845f0396018c064853700060d3492588090e8e1ccc92792c9080e0e4412b80bb1b16361c6c48d711b0635dc28c844b040242da05dc0030722095c03180c90a6a14e41a6830906de01042ec853b25821c7c38981f3225e043c028802f0176020a22fc00300b60d3496486630ca610dc08a811702ba018c0018391069a4b2420386630ca610dc29b924b10121d1c23c80410a6a1c6c22f90f322b11c6e03180cf006614dc001834d2496202492785350a720c241b78391008214ec02680dd005e020c04281f30e3511e66b68d7101e611e242dc0d5019e35ea38dc7330e351d1e9df8e7d06863a02399c143026a374238dc70f220e029c6b8847982de)) (q (ReplayFast.packedGroup 6 0x134422f45a78372222a1e2c9ad09de25121c8c66d04de0f1200cc0190dca169c1c88733123a1c0426b8329059e0c344cc473380321b9445380190dca0e444f185a713da27d433687470e6626645d288210f6a1cfa3a3c07100de00fc020807300ea15f42c492e913911cfe00c86e50b4e27b4038806f00e601d43a3473380321b941c889e30b4e27b44fa866d00e201bc01f804100e601d43998b9110421ed439f92e90afa1d1e96e828311911cfe4f689f50cda278c3998b9110461edc2f889c723762522399c3f906de278c4f6806f007a00ec020807300ea12d421d8685138e16e44a483e50b120eec832837d1d8d0e4600c86e50c3e229c4fa87330e7e24741c884c113311cfe25a80ef073242044cc84bb136115c6038803d008201d421a843b210215c2399c0190dca169c4f6872d138e19bc43291c7104644942de857d13aa06c4464825f053e202a396c03f00821a14300855a8733134442a877087230064372839100321b941cc45a7803200f402086830b4e006437289990e5a26c4020803d250613844c3472f8a5a442a396c47900311c7601e80410b4d1c6e2f786e08dcb1c6c37291c28e371c6c26c84d3096a01c4037807300ea1c7446e86f11326213c33693eb050622da38ec4e700e201bc039807511be1bc497988510cda0a0c9f588b88e371364269899509ce26b238ac1871dad1b9601e80410543194432d843a80330a8437880188d433f14801853f1fe516ce7fb93571e8900664b788a7054227d443285b3138e00644cc86a1099e4ddc0dc814d11da098410a93f722791a860dc85fd12de19fc037803b008201d44d884c50dc6208c8928799123a1354225c36725020e7200cc865037217f433f84bf0dc6208c892907f0b7a1e6448e80191362138c4a440198afa00f400c803f00ea136c8408f4b0896104c31186a10ae6407c24283248b67229c43285fd0cfe005c01f80410aa61a049ba855913c618142be859d123a275c26486090dc6208c3db85fd0c620eec4a442a1854216d424742a1854205342d9896711ae248c99f88b104ca1bdc4ab86f525f625b44b289610cda18341de8585239e39622d9c6e5267e1bdc2d988d1011a22ba2d9c4f123810a862d982a10dcb239c2da88c30dee26ac49f86f515be01c403780750a120ef425183e9057a00f4020905720b6104c7ad42a18dea16cc15088e5011a4cfc46042a18b6647c42d982a110423a34322c5b50e290a8603880750a12128c2d9846d0ce21e8c3da933f0dca162432286bf05421c56462808d11d50a863da8639098a0a8497d88be85430a8414f88868c8b15f423685090ce201bc01d803f008201d435b86910d1e22f445a8557118a175430283e9098a19149da84df1d9222b2372c8290d12470a31cc68d0b0a20a22dac07300e201bc03a82828b67259c37b86f512ae25b44b2866d0bde3964411881b0f6e42442d985b50afa16140d889608b6b2d0c49145b391ae22c48df884a8acb17d42fe88568a9b22bc49f829f111514ae46288a3053e27a2247c8c912de27b404688ec891b17f4787447989b242fa23ac97b09ee263a22fc45f131613bc49544738cf6458222fc4e509f624ba225c9e30afe275a218c9c90a0224ca1e7c98700820c34493897509de48444bb434592ea140449543019caa2012141c3010506020c99f8345079e112c880843111e6141c48e444b8896141c281898688972524282892688630f3c2188507099e234407b82c5029a222c4a283ab84c219fc26485fb075510c61e7933f114e19fc26788ed01ee09840a689f5099217ec371881b21220adc10a886487bb0bc483f43cfa67e0e621d5d1a105650d161418083267e0d141ccc3990a0e13cc4974399929213c44d8434586020a0c041933f068a25bc1c8c9490996140c1948986868b141428389271246132c194c03d008211ec21a4301a67e0a0c041830109fe13f44a4430d89fe13e44c34301a67e2664283892a85b30b1413091fe85074cfc16c894d267e0b64141424980a201342f485dd04910b6616c82dd8a0a141c49442d980a6013c358846307fa0a5e27f850712590a0e029804f09fa140c4ce89890d62430a12cc34505b1026604c80c281fb03f490e928a8307080c9f6410d8bee1b9202fc05f02ce017c0868161001a060c6ec410d80be123401d853b0a72159202fc05f01a200346fa406386920c9a02fcd71018a061c0c88d7322ce35b202dc5370a72177a006c85b241e14aa001c10d0006016c91e8063221a101c2478bcb06de017c0068d8904ae37b402082591baa013c16e817f1b4509660bd806283a314d429b8328801b000c1c8800d00c6016c91e810d0a2a3a22086c1d1001b018c02f813b006a000c02d923d091e2f2c1b7910d080e00341c8885b021a0a0c12c873b0e7a03a46bd8b971b0509660318003001a0e4442d830c821b018c001800d0722216c02f813b021a4a84031800300b6123c91e885b00be04ec5e5836f221a101c39680e9022235f413792451aed0436031800300b6123c91e800d0722216c02f813b17960dbc88684071b164a84074d1070e5a0434053400d8006016c91e848f179617842e883a104b20c040748e8b1c9200341018e5c81d303a414b8207040a38da074c0030a6e0d0419b80e8852f0964001805b00be4434203929100c5003614b804b0666) (ReplayFast.packedGroup 6 0x9ec27b80730c5201d42dc803d008210d41948465130615744bd42ed9052200c186427b84f6227433c864484f709ec2fd840d003200fc02084d105da14f42a9872d0c02155c2da877112ce21c4425855b0afa2584843868b0c324bf41648fb711610bb620684d104f617ec1769147108a238c29686190bf61b4410986dd2282208c44391250eb617340dc907f06ea08a2176c40d0a5609ec2fd8019006220cc434883d10f221ac22f908703720854844826110462084892875b0ed61ed483f85bd044a44dc9c9827705da081c09e8cf50ef914ae00c8871109625743c988d689a319d433c877088bf006401e80410d161a5443e928310e509ee206827b08be211c4258849224e134439a445f84f621621e7c217180109ee13d8697081a0f3c301444ba0ea3d5a1e7c0190fb6421c40d9075079e259c3998870879f421c40d907500320f3c3c189130e6621b21e7c3cf0a56240a1e7c6e708961fa428084ef079e117c2b88c7e8fd31a2c843881b20ea00647ab886e8fb71a5c00c88692282221a3c1c4d721011a5e3368679113d09ee20686970cea19e413d8771911e1cb444c46978df6180a206c6970df600643c187710d1621f444f840d12261b6c40d90910e12239a3d9c6010b69103649f84fb081a264a3c1c82b21061c1c36d8783003221b44448709119d1e0e4158707212a206497284b521011dc600c877127621e0c30b886e8ee300647ab82c510d51cce3458f568e130b0c3ed46978cee191642c8603803221ec8a088e48b6b00fc02093c88b1f0bc4264839884f726e448886810815006613d86fd003213cc3994449858a4d32205c03f008218142ad4399a38e448483f428388760fe414140b9808e02e21a2c5cf0517175c12142838506180c4bb428389d613dc4c5427b80320d14322827b0b6a22c415f88d684f701c4037807300ea0a0c13d83990d2e17f400c86450cda1a2c1a2822b00620a2c41a88ab042a47cc4118821224a1d6c3da858f08161c2445684491182182c2c48dd30eca1af40ef814519991c2629686d126fe22ba224c041115e13ec27788b724224702205c58f0f6a085434586d104c206e48a993d9081644dc67a440d807601041b384d524fd0a2e322827b07320064368868b0d2e14b414582bf110d0a2e843829f04be4e7213dc01907321914336868b068a1b4402085b50ee220843da827b12ba22f444c829f081a1afa13dc5b50ee2206c84886970032191413d82bf27d2220a13dc771103641d441087b50eea09ec2da8019073219143368345007e01043d985590aae194432a85cf0c020a2c2248709110511263b888210f6a16d400c83990c8a19b434584490fd21afa224c3990b6a1dc441080190c8a19b434586d1008222ac206c76b053e097c206827508263932145c68b116225844478575053e097c0e786bf0516119408d844908ba253a3d9c77110421ed41cc86450cda0064345857d0d7a16d43d987e9853e22aa3d9c7710c8a006440d907504f616d4441889b0b361c2644e82cb243d09ee1cc86970bfa1914336870907321a5c2fe86450cda1b7400c86450b6a1a2c1a286d1104209ec3d9895d117a0234471427b803216d4283827a8f6714bc01f80410afa16142ab8601118225946b2889c84f720843da88230fca00641cc864521c619b434586bd0fd209ec457477187321a5c2fe90710c891a5e42280190c8a0afc2da88408c8b0e641a289670cee0064038806f00e601d414188c30d2e47f4473439993d20d14322896c868b0064038806f00e601d43b8834511d60afc14188c4868b0e6426c87b3068a21343b8868507320ca400c86d1109e185c1ad850111b625ec10a92f6909f0064038806f00e601d446882bf050622ba426c3991052200c1868018905300f402083f708f610e2403c9c30b12277a401c03d00820fe4265843a8f6700641cc87b3109e132c42483290a0221323fdc3f9099612c23d9d129003115762c4860b0bee19bc345803b0eca157427b8813101a1edc3838631174a0de44c2847b1d951dc61cc84d90ee11e6627b89928ee30e6400c83290c3f260c280893e886310c44bd43458732006430f84d706520b3c186c6e7061a0d1230fc0190b4e11ec47e80190a0223ca2d3c03d008210d426589008a5713bc479439980e201bc039807505060e64295861f003222b415f88ce8acb0a7c12f82728a9b011c8b6452b8aca187c2d38733073201bc03a83e30b0215f400c803f0ee2153443089d1128a06e40d883b90a5640422a6c5810afa00648db8823104244943b584ef109224d483f81b1115e153412f922c8ee313bc44545a78e6600642b284ef1092251426385a70ffd1cfe0dc87fe8e6724bc28380188c3f006453d84ef127d159600c86e70aca187c4cf456580321b9c2b2861f8e5a1c02301c4e512e9159600c84ef12650e6600c86e700de00ec01f804100ea1d2c380861f0c06112c2b2857d0c760e64399898f09a20d9c9404399803216041cc893509de26921ccc57d0c3e006429b81b107321cfc15f88b709f622ba39fc8dd003213ec46847338e660062372c9910b12263a225c06f0076010403a893f09f6264c268844a8ae3134427d898a8acb00fc3a583c50aca19b434585710d761194372473389f624ca2b8c66d101a1c1c37184b50ae22154329877108bd1b9601e8041086a))))) (q (q (q (ReplayFast.packedGroup 6 0x208440d91250eb61dac848907f044a44dc9c98277056e0cf4101813d04a900f601b91e480770f0c18f40318cee12fc8a59320803300e41bc83392309005e7ea8ef1046e3f2a00ac01500620a0c037803b008201d437b83e9002e00f448889a9003200fc4dc8605073e0d9c2718990807f010401d8015050624441ce84b513be0ac43ff81b910b100661418015007a24444ef801910f60ac42be824f137217d49e688e4807b005c0378075050600c437b83e90de2005415880190076010401f89e910fa244c33c85ef073a00f42be824f137a4bfc42e403f802e01bc03a828300621bdc1f486f1002a0064038803f008208b40ef857d0b1201cc436890312120ef497484a311f244d4423824b207901ce01886f7002e08b40ef85890afa01bc03a807100e6093c2789104845b17bc1e241df802e00c437b80150562077c48c890316861fd40f5c7072589077e1588673002e01bc03a828300621bdc1f4803b00820e741d2803d135a2d0c3fb87b5102246b44c2403d896a183400c86e303be208c3db8b4310ee092c428401780de01d414180310dee0fa437880150562006401d8041128a21bc49c88f3127e19e4307839d096a005c0ef824b1091005e2be8589049e24ca00ac0310506005449c86f7125e0f0c4248019002a21bc14189390c1e25142fd82b10cf21b3c037807506de0f9401d80410426092c75a90371c7e0df41ba90da802b005400c828310f61834158887f077620f42fd86cf06b601bc03a836f07ca00c401f86f7210e21dc41184c70f4e1edc1c18635043e088c70e85cc802b005c0188283002a0eec1dc86f7135100560378283003201d41b783e5002a02f401d803d03d6088c1168e98807b17fc109806f0506186c1ad807506de0f94158803d007e390c7a7900b1c7e09c43f68f7b0fea208c31a86dd13bd005e1418859002e2182116c03b1d6a08d475d41eb850601bc03a836f07ca005400c80bd007e02dc78140178be20ac436786790dba0eec2f8861b06b601bc03a828306de0f940188015003202f400b80731046206c3c087b70c6a18c42be822f076a367418893cb083208b40f58f08845f0eec2f88235045e398c9e5403185620a0c018801900de01d444089f513c6252430786790bde0c344d883e9077a0f3c48e832922b50f3e01889f50bde0064440860f007601041ce84b517220ca641187b7079e18d2186c0310506278c4fa85ef003222043078949056200ec020830d104620843db87b5065225bc20584b5099224741ce876110c910361259308881700c414189e312920c3441187b70562102c20686fd13d910360188019110215f42c489c7049e24741e78d62881700c44fa86790032220430781df079f092c4324329806227d433c8329099613f44cc4329806200f402090bf065210d44f6898708ca1d1c34786ba861b00c414189e313ea17bc24982b085db17bc9e642b18062229c37b889509e2222a141c6fb050600c401f8041061a0f3c37a89f5138e23b433c872d0c021ecc2ab939104c225bc4eb857d05da266425f82b110c90bb601886f513da0bb430a852f042e27d433c840b136213147db86de881700c44fa86cf008248444a4891d0bf613248a243cf861a00c4038806f00e601d41e780310e5a1bd424743cf8dea2722186c6f505da0a0c01889f511da17d49e642ed8062006437a8880856300c400c8881042627d42fe82c105610a0e01886f5114d08e610b823884f719f48e5403180620a0c4ef827b05da092c43042ed806209ec17689e90d160c3422587f2861b0f3c018828313be09ec30c8633061a201a1e7c0310506277c1e2c5f310c10c36319857d049e24646b1894485db00c437e83c485770dec81b428384f600c445186fb13d21a2c4758261241109ee018801910fd093e01f804126b900c6018824f050609ec2f782bb05da451c42242ed803220f415dc27b0bde182c00c82bb10d608541628640857700c4127828304f617bc305803f0082450412588870dba4bfc41188e30f6e181498c8556850719ac33b867508162572127c019049e21b44358869058a006401888710db6206c84885a51079093e13d85ef049a093c27988df059a09ec01888d70db6206c83a921f0dfa239a127c27b0bde233c126c2c3079d00c6018827b0c521b9c380824f04f6093425a84eb003200f4020928310e6224433c8b911036424438488da849f00c4373803d0082093c15d8683250625dc27b871d1315093e018801910ee093425a827b0d1619b45c8844b10350936018827b0c521b9c380803d008200c43419283050500c61768031049a135c21385a6849b093434286830cd609ec01e8041086a0ca42328e5904f620843da824f0d161d9423a424f8f32260a126c6850d0609ec01e8041099610d41948465049a0c32018c27b0062093c186c66b1cb1093e018827b0bde200c12784f71cb219b423c8992849f200c4148ba712e900c613d881b20ea00c4335863d0cf220a440190cf049e0b0c46d84f71125093e00c887309ee21d2018c509007a010423c82ed0d0a103401884cb086a0ca4232824d8c3e20843da827b0dce01c4037807300ea1a2c3b28430806320843da88230f6e101c13d85ef0c1618a400c803110ea264c41c830d0dca1a2c21f86330c621aec35e824d049e0f040a290b6881b11e4176868509b2) (q (ReplayFast.packedGroup 6 0x3bda434c17b1f41160e01a820501aa04ec2c148659eb605e4799486181aa036480140ad844602b20f4ceb101a23f247be8eb103fa088c0f480b890bf0cdc05c42e1a31e0c94170843a8273011c09c485d82ee05f4798485b82f23b9a42cc17702fa3e5a071c13b022242c4071410b8276042a42bc1791da521562878f62872b04f41ca81108f2f3d1c05c8f7c84ab1a048474005827615b412a8731000a1e5c1794349869211540a484a0909f13cc4274851a3d2137a427c6d90dae213627391d49097012c0248fce90932124425820503ee409a425c849204207ec818484983f2081c1019024908f05049ff484583fe4ad2421cadf07860ef461248419ed63e940bb8eea8e2b05d4007c00f03161c52007cee903223d9a003d11f0826001c007830e87d70ce400c434d869a0faa41fc5851f99190610a864089af0d7c30684d6907b17f462c483b8686081c35c819c8867195c3338432837f081c01a813d037d20e61aa921a906f1aa4376862522e920d63678cec906728441258a908c7b14b413086d50d324cbc31e482ba02a41141378f5c90533fcc1be8eac90333bdc7e882331fb11f761e187dc902f2a3c8cf89fa8473092c11c4811809e014402c480b80a2082c041480784962a5a401c4e316491ffe0d481ca8fef08548f547f38c1e18343048aba8fdb19ec33f8b5e8fd32b741dd8ab88fbb0eec52647db84f61f7483f47bb8076475c5ff403b80762f141de8bbe80832cc452e804117cd1ece1e18c0e858f0b1c16082cd16f10b2e55682cb15391ec62bf879c8f5313c42768c868f3313cc9174793852e0b9a3c1cfe11f8609bc79e4781810201f424d47619ebe09bc82345998a7e0cf42cc46bf8ec21afc54041f586d60db401741bd833e07d40de921d02bd1d863b086f714e91dc60a6934a8ec313c4527472f84061f0a393c66908660b9400146bf8a0e293a31ec57f0b79170e14f86910d7d166e1f8835d05e21c642a487df0a221ea41bf454985e2457c38c44eb833216842a444238e4e18f427584d32286108c32d83ed0caa137426c84b50ee21e0468f8c5317f217ec5a4867904c21b8c41188210f6e1cbc9a388011a46349c2e1859b1a520f0c318857d211e4ba42e787608f030fdc26c910e8ee313ac39384d91a8e134c2708d2e8ecb17c41e18b408ec34a3c2ba463d8c7a1c9e1fb84eb09b2134c8878cf28c7b13ac26c84d30d1e18f453d84e11a5918f627584d909a618f469784e11a8d18f627583f709b2134c31e910f1a3d18f639384eb083a195426e84d30d321a7431e84e118a62e7c693915b21721674411857d1a4644942de8a728ebb1ffc0dc8a488e4f13ac26c84d316aa139c5a444eb8eba134c1fb84d909d613943938c7c8ebb134c1fb84d9215d1d1e9b789ce8e6b0984397459b8b364f7a399c47f08f629ea372c2231a011af62f887b7267a1732187d2ab06f20c3a0d2c051034a16d2335c35d174a13047f74661a1be0162183c24b060d197636987ba8b5700cc01c8ec11d721ae475e41178cc2045c41f86e51085045e01980370bfa045c35e8884822f17f432e8033006e00e433c91c7104620843d3875b0ed619ac11485ab11aa172c41b88e1022e0e144664661806600dc01a883b11d2228442f821504c21ccc11487590eba1e343b587a90d8a09dc4e0867f12d6045c48b866112851cce2f986fb13b91b9633c93870b551af610a86bd0dc116ae33c86e4822f00cc01c803522aa0c1426e85ad0b563afc7b080b1022e020a15cc2b90a5119ae01b80350cd51af63af82288cbb17d432e919c864300cc01c84bd06ba17c419086bc8e3b1bf438e40f581ea0462396c82b0e0e396238ec6f713d6141c49e47098d4620c2372c037006a4fba362c037007219f42a246bd87e24d8234bc277227208a2335c7a30ed64d8432682768cbb448432e4661806600e4824465d806e00e433a8544802b00548254645802a49ca315c0152119188600a8ba08c3f005486b461b802a4d4230ac0152621180e00a93dc880b00542024601802a4d622ffc015262916e600a932487b700541ed45b5802a4c4a2d3c01512c515c600a92e28ad7005491043ff802a0ffa2aec01521a900be00a802e81070054041444f8a020b9a09cc139089d0aee2ae82bb207e0de481c42bb86fa0aea2aeceb71d6a0ddc75944438cc6110c00145538dae4f02298c247185914ae331865b0cc21954903424f8bfa093a074c0cf01d1135e36792f689a3199c32e42218b820882265c679101508be025822e81b70d5406d448f8a7615aa20dc67b083511e62fb881688eb17dc362445f8cda1ec2225c60b19b510c60ee8240881717745c443cf8d5e4c6a1e5d135273d0f16368937e877319f429843b58cfa495a1d2c67925e90e0e369862a86eb00e4949432996b2000a0eac1fb03a900661bc83cb0e3e029c000800b00310c7e1fb847f00e50a0e14189b509e22532186c17d031e3dda158ceaf20020de47fb428389e6141c498409d80a6013c1fe809c84e312ec4fc424f842a326436e40fd833e03f211ac3a307420d3406e83e8845f0cdc01e422d80f601e42db41df80b2474414a40758cda19dc66040738d0610da038c33906824182037c5ed0d1e11ac310404199b217e402085bd0f1a20842498cea808333642fc8ceb12e2124c01fc21504c206e433e85f91046) (ReplayFast.packedGroup 6 0x13741d1839b01620fa205ecfb91e6e3eb40af8fc0807b012c02480451e0d006637b80d9007a057400c409b9efa0dec1a6403d81b2052c217809b007a18a437892fb05ee4a3c84785cf0bae1bb43548247094202040e280250486057405e41a78a1e3b1206cc6f725f600f437881a701b211f43548c49064e00b40e540d981b202040e641a78c521bc404d803d25f60bdc0d3816504d90bde1ab881c84db4a3c342908f0b9e175c37682430d52091c06083c8817b02f41e441a78d0a4bec150843b0dda0fdc2e782f7211d04de01a803900663a6a04dc03d0de2107c1a7888b01361bdc06cc4a100fa073204dc6f7085a0f4401e86f1084a4bec20f888b02da0364355909905ca000c2a786d70dd6026c1a78247094201f409b81c5034e090c05e41378de2107c445834f094201f401e862900ae0c1409b85e511360c3401d82c10fd104de293853081b3153c97d82e5000610ac36b86ed0022040431281a90cc209b2064c0c901b101c62c3807120d60cc4832413382663cb409b8f3a8f9f1d3c01d87e904c2092c10b87dd10da291c339870c8c671d3c01d87e904c2183c10b86330f9e0ada3a7c62927860ef43a741119e9e40ec8058111205d0cbe0bf832e807b1bdc01e444d830222ba1a6c44d253507be0f788a2852302e444941ef826a05047c4862f1f21032606a80c881b3032406c80d11d5900f61a6801902ca18a41e8803d069a00640ae81ef05421bb42e785dd07460f820f7c6290de200f41a9841f111648ca0f4d031201a09bc7a840e39f923f947ef8f4704de07a201ec6f1069a00640ae92fb07a200f4150839d238645d443e830c807b101c1e88629069a1bc497d85af003205742f2841f069e222c44182471012128403e813111320c2414885b122ce031c44d81ef10922224117885f02fa0c34440803d01c52266013933a865f143c795401987a21bc4314832f09ba10941f0862925f616bc00c87498e9205ec455862f11310cbe97d83d10de218a40b6842d11620d4c19786a918921bb416f83e10b9e0e8a458d2fb07a205b4216839d0c521bc42d78019116a22c43a448b58c5216bc43c8887115522c631788ab82ea05ec7b7401980323ec431788619f4e061c7bb4019a13e3f7c7fc8eb11efa218400c48838b464eda434d17b07ea1afa1a6c6f70699179645885e4869b18a43788797085a10941a64797a5f61a14974855b05ee173c8d6434d8c521bc497d868507a205b41a692e908760fdc17b434d8c524bec3a58685080e107c44582470a62202417b855511060d3445591750f2e18b443447978c5e0c321a6c629214e1e5c066834c916322b4457862f02f63e52457c17b1f2d22b67f8862f1fd5220e31492fb05ee14c41238407110622ac8ba885e9157459c90c4883a14e1c3c7ec88831d4d063e77e8f7d031e3fc2038c33300e1161e2c585930b0e3522453c1791f19110e329844290fb18a42d7803b0fd2215c1608ff102fe3c72186c30d02fe21f2316c62d00761fa412587dd148e4f3450748a3826a05047c64103820615721e4c3c9001d1d260ba874891433dc43178f7c913f3f743179006913b3e8c0c58ef08e9305ec7b640d78072035c3a440e9808e03a21e8c3d1241e05841e4489ba5f6189499f91788e1f1c3c7a04889819622221e8d20f02c2003a065c0cb07a122263cb8888913305d47b4488b8d524bec445487b827621ea445d0b308c5217e0bf888a8f2f1e5c7fd8f771e82217c80148958b9e1bb23cbc62f0f2d032e06c80ca817308140fe8203111e404a00cd0a70c52006409b81c107c23f8a00cc4070172011c314801900160f847a084292001002e01c87130e3e0df494a800b2309224e44781fe869b0314068834d1d591e5e3cb83331ff9224604d802e91070edc06988828fff1ffc0e5853b0cd1223e0f99197109107fe0ff820720191d2619c87c28e1f3ce43178f4685f33d343178f5883833f4c3178fe4806f00dc29f833d05f1057e0ff826f253e1cc43a481c123de14fc814411184de0442074c04b00923e1a02ac1791f2100f601e83410e1e09bc7c881771e2500f60748055111e00f47c882011efd00f60af873102ee3c4c01e8efe911f07fc103870f9f0a05dc78240e9806a02e4074826f1f1e3b7474f92c3008a4452074c0b9006a3a7476c8f8306f60114074870e908718a44218a7a911705ec76d48899e723f2c7ef81fb1105215e3148857110f217453d4885804a00a40ac4133827a04ec0998f7290834a64059471581923f647eb909f1fa63ce48538ea7027a00621e4c715108205f40bc8ed4819f0af455140cd87920f1c1df8c1c8193032406780d71d69032675380d31fb1031e06480cd018d0c361868ef6819b034c0668e94818f3ab40638ef68193033c06b80c91d31220e7ec8fdf1ee20d0405c48818a2a21f2186c30d1fd521fe79c817f1da121f60bd8ee090f7050409a8f2e90f3143c28a903e90ef3cd40c58ed090eb1b5c09681290d5642d2439d1c31a190f468fb83d11e1921762c28d3090af210c2c48b22845f217442b8ecc822304441178730849f17bc31a87f521061c1c89d8e590d7e19b41278c068bcb3f540bd8f8a8ad317bc33685688ba7174c2f283a090e344ec33a91f890df1f7451e83bd146d21b652283bb14a121ae7a08f3702e63d6a3f4c62922ca1fa455a40cb8196))) (q (q (ReplayFast.packedGroup 6 0xbe4268400f8de20cbc00780bd191214540c0905c801f0cbc37886c9050612e4013920f0162058416d8083001e10c4501839b048d009e2e9802701ea439c0b6439b82ea06046f2439582fe060478d42db87360b6c1a482c1059a2fe460a84bf17cd0cde31483370729101659c857f18110f4616682c505950ece0bd817f1dc90e6e21e824b05b50e563788380801f1d24007438199120dee279884c86d3122c1b4418f831e216442d4369809e280c228862a86933c2c7ea42db85b62b1c56584bb15890cde63f83e08257012c095432f8d964baa184c66d1cb10bfe06e936a85f315d419342f78c52005c38040b9911e02e20dfd0591eb6410c0df905e85b70b6c25b84c515a90b6e56884bf15c10ac679083371e3d0a869f3840485230d042cb420f8b42150a059c0b3041d069e0d382b0851f4a3c8c88292834f069c414426d9f463eac3178fa6838307047f141f583ea4a8a12ec70f227e0702123ce051bee18bc70742379ff63f8c3879003066e00d601a913e846b2fcc2608c02835317b42f986be833f067c12581a8841f2d6c63141f1982e306c25f8c2683ab075483441e98a420f820eac3b31e5506a635f857f14ed069e1bd83771d55067e56d857f15b1061603680690941057e3a488611142057c31788ad030a3eaa0afcfd5030a3e8a085c017021504ce8868126804f0e740138369234d027e1b4809e8257011c7cd41278ba217841cd41118ba217841d141038cca198c081410b8de21bdc24c40fb80da01a424d40e9869e0b6a066c04b009240aa065c07b00ee127a063c84901d21c4a05cc291017240241009030817b227c80040bb82820dd204dceb12006401c04d8ffc816716242c28c5e814321ec09940938c164f12040c21509ad01e658a8b1109762c4a02bc761202d006609d8018807b494c0b98db28033050417c4017803218a405086f10dee02041fb8457002e10bc21686d725f61bb405991730ffd005e00b801901421bc437b808108ae052431492fb0dda02cc2e7916b0396073401481db024d005e00c80a10de21bdc040845723860fdc1a4804f0dae101c31482e5084a10ac02b8003002203ec94787ff0352464418282ff00f207cc11f802f0182005c01e80bb061100f600b814d01260c2406380cd0c5a0d0443f88792521005e01e87e90c5a005a040c149094202040e28029025102ce36582f6807b00f4387900310323f8c7fd8ef702be032c7e88035027a0cdc2b08728814302843788019029218a497d80b30b5e1a143cb855b09b211ec2e785b10dda04ac08a82a08167028437880190c524ba4059842f084210a437b8349021611f422b86ed0b9e177406c83e1034e07a497d86ed0c4a1b5c2ec86690222097431483e1087e041444380bd10e60cbc7e88fc51fd63fec77b815f033e08dc0ea40bda5f6221c31483e127c207c41978837069a02f413641f19fe6400475686a106fa13c460f41a78dda189497492fb10ae1fa432786290f7618b4160863302ea3fc2088c28f035a07c2085c0190166045482a40bd910e100443c81a70cf24b14410876b04ee088c35f93650a7e418a059c6290166136426e83e1016600642138149017a19643548874817b028405984dd09b21bc400c8349238602f43a792e9080e05ac0b28247019209b4088871502763d3a05ec0b3084e1b5c00c86ed0bb203ec20e80a10de2470c97d814908ca4ba426c84dd02ca12d4203816b0216083c11a920502ea02f47d682231d49042e3f488570702092c3ee886d148e338452040b3814218a415086ed0b9e177437b80b306a603641f040b381661bdc05082a10dda18942ee85cf25d21bc4203839b0e9e042c0b0834d04da091e80181751f81042e064810b04da07a682f8181200502ce37b80a105421bb431285dd0b9e4ba497d86f10032101c31480b308fa03641f0824704de03340a6816d10e607a2137d053203a09bc7b242478c520f844438857041e2154287901b04de4142059c2a10dda17742e781490942091c1a9839b222205b463280b287033f7c0c09034841f0f447a040cd819a1f3c319415f9dee0ecc7fd40a18c52006437892fb05ca000c215834f083e10942168149009e101c43a847b08aa115c2a993e121521bb412e828f2386225413c85dd0c0e057c2be918b0b6e08b441c874b03e6030406681e90c621fd48418707014205340b080c9041e093c184c18102fe3c5a11acf4f205e09bc805420f8216205c1258a1b143a41ec50740a18c621fd43d2840702da028410782350a621d141c0835d26d108d643583951fc605cc821420f9f7606047d341e9819a18b405d814d0c6503362f785f3270502ee31680cd03d2227443b8879027602ec2b641e98fd200ec31682c11f65057e31492fb05ca101c2aa820f010603140af80b1074205b411a83b7029a0c240f4843b0a62153c2f68bb50cfa13ac6ae454f95ca1afa298c5ef14b64b1221dc887049e0604287882a849f1e0c0ca8ecf1ddd07a612781e90803382499c8d4a86130c242f7824f04da21c440386be86132db45da8b5c84db09b412586bf0b12286a136ca970b122a620afc8490c524bec18483e1004e2264061815f10d609b41e8818102ea3eea1e8cfe304de3f121a6d0331fb205cc7da426d82160e548268fe30b06414a085d03f1e9e3f64287810a82bf215c316840081b3) (ReplayFast.packedGroup 6 0x1106220937a893f127c60c83c31901127e1de91e6892f2c9c583808d15f1123e3a08786891719cc2e142cb85962972107c5ed041d1226688829f172911f63368b9088db188c12244579a5a02345cf440199820afc5c642278be6092c1098226877f323c0468b868587085c16186e8843318fc10c43a78802353a189c65b08710bd633686ba84331924321864b05ea12a20e9c52f0d9e17bc33685850d1a39642b4882310421f943db87b526ce158c318935f0d7607dc18983bf074e051438885cd216e1d4c10b8219011a074a22ac605060a1a1498e44518b1216f2124c36d06d6092401742f58daa0bd2215c659085511262c2856883af0fbc0eb42658cf220d20f4c67703d107f634e8265100100660ff8019202607f4818443b830e3e940c98f66852b204414a442f8ca6198c4f080028033081400c442d885a11b4881442da732339a215c6530cca198c39343a580fe0e92214c6530cb21b320b9c1731fda05cc7d481891df1061e0c3818d1ee905ce0b98fbd02e23c620b9c17302fa3bb2213cb1d0a022cd2212c79919f6140c64e440b8d3618dc60241ef83de1f0a202c5f50cea44c21d9c67904c21c321d2c07707d10e6e36386c10cd10e5603d8532872728ac15e8a34871b079c02c41bf837e4e12165c24b1599033e06782ca8713328c9768cea869f14b436a8261265e41fa19bc337069d0dee36a873486d3085432e434f869e144c28a906e869f40142889000869b08042cc42fb8d060bea19bc50b0a1e14347ff431b857e023467242ff85fe13142638c3485ff31b42618ce2806f000c01b83751c350bde6a08bff057e2e8a0dfc2c5037d0b8e001837d06ee361211ac23517890ac6158833d06623c9a164c885113203e444842af8bfa085438642a986a64b52146c003067a0cc4740425786f2095a136c2c1074909763398671165d09564ad89a305e2241a11bc4e709e232320f4c6791651036637880d88353332c2788c76822f325c27e8d1881b311fc00486cb0df6045c06c84f303d1036623f80091a822dac6b38ce5150e31bc2c79087148606a46a888230f4e32b496884e305ca34a412a85d501b107a65ff8b4f1996073669f844914f106fe1668aa8822f045c0df8009192e13ec9d08d18837f045c00484e509de4e84646411788fe00246a08117029a114c8f08d28807f208c01f87aa835313242628c5c833f06e4848913c831713ec5ea415f85822b8a08cc4e31339045e6a08b6b1ace303c6728a87042a098426290f523c503f60d380b281bf35f46b98d6f1aee03f46bc40d987fa4eda04fc3b31df5003e0c58ef48013003c0b28009013e18a432985d1001e48f432c85d90bc2198c33286ed26a61c0423f8850813f003c0b280090c52003c25a809f05fe17642f18245047e41da04fc5350bb2196437680ef0cc6199432993530bc60edc29b8243033e1c6c24b4009813e0bdc314809f0e020abc00440cd94f60ab461740ad8f360c6a04fc6cb00130024007809f06a618a40f4936d07260e241c680d8813f002417b8009013e18a4007870109be059468d409f8012003c31487010d52027c0a486ed0b9e17748f484252745027e08c800e803308041038849038e4022004c00f02ca037c007809f02d603240b281690d92122c23f86a30d6a12d40af804f08a2115450186c3240a19a413c8849022e08e426f80ad003209b4425825d031a002200cc849003206fc06681a90e7a14540cd41bf8c5e0d046ac877d0096012481141a98ef61c4c1548333209d02b6424848b140609e422a80c90d6a0d340d4836f08aa114435181cd037e1c7c11b92a9015a1ffc7d64239a7ae180a11bc45508a20dbc17c80a7010a0da20e6cea502e63aea0dfc181037d06a6425823682bf003c04f811982ca057a04fc6f1001e05940b4809e81bf0e6c6ed818d1bf9027e314848901be0edc364848b0d4612d40f483e9047e0bfc1c98389071a1354033908f026e06a40e6809f0792114422a8119024a08e4370819f0ae615e42ed9204833f112c0d488230f6e18c431a837b033d08e69de84e7092e475208cc44b03521a8c50185db0ae6046437088230f6e18c431a884f033d027e364848b04820f24228845505c61ce411c812526b6481401785e7013d08e650185db22f104ce1258a34823304cc08c823905920a347378265080908e660a8a8d04723582146c6a30d6a0a348728a8316ca2ce44e98cf71a9504ce5d68aa1177a2bf45148b7717660b0c3d8411995d22aac5788a070c120ec205ec3fd2115003e0078629017a4f8438040bd801e0bdc8d486290e0204cc08c816122ce02f4157c35725d601f497d85b6817b1aa431486ed081602f208cd1a902320f2415783368233483c05f816d0046046219bc6a90792052437684a30b9e17741a791e9017b12e41ca80bc852b186c14a4133801e18a417b936c801f11fc19b86cb0de20a0c0078d090266108632284b887d7034c1f5441f8cce0a4a056c0d1015910762fa887086cb04f442243078be60c1a197c5ef168507fe10181fe85f30d949ed42db890a1c2216cc67905b1091e304915681eb1b6430040278d5a1882007c6a3091211fc2458337001e009c0b080f6804f1bc436486a3066e122c23f832f0912003c36c80f51a720a0c0b68101004d06b64539042804f0ff436c84ab0b6a425c2ee848f035a)) (q (ReplayFast.packedGroup 6 0x14dc29a85af0cbe10ac001813b1d22103c08f410f8156001429b85350b5e197c01e842b0a12000c172812724de043c188813d027638347488e8b001a103c1bb8c39186230cc61a88fb186e19b434686090ac61f8c3f287bd10264c5c423935e827b00f42f085370a72207c196410f807a000c17281270156001429b85350b5e197c21585090c8a04ec7068e911d163a04087840f02860ddc168843f242504ee00285350a6e0e9c0688329099212fc625410f80060b94937803d024e197c21585371c1a3a447458e81001a103c1bb82d1186630ac17983150e9a1eb41e640ab821e016c01e80050a6e14d42d78e931d1e196433184591cfe111405540df800a14dc29a85af0cbe00f421585090006166406f800701a23a44087805b1d02047c168844506de484a08fc5e10cc600f42558e910cbe10ac32c84591d0211146158cb5098232da087c03d0a51037e00285370a6a16bc32f803d0856000c7478e931b7a104c06840db80ce01b41f440d98e6e00141998053009e14d429b89811376272c0cc8112807b05a406d80d900060b942f086630a6a043c9db816b02ca446c43486f5007a037c26f410f800a19642ec86ed0e01036e00281d10a6e14d42d7862901b2178433193b702d6059492285cd080e10bc1ab90850416036c1fa80df82ea0c5a06dc10f0a2e000c08f80df0e461d9c09d80db07d6390412d8e528277000c7018dab1bf204f41f54139800a082206cc5250a4605a406c411f8b86037a06cc1650b3205ac26c85a10a12000c17285350a76145c0e585410dfe043c43480d9023e066c00090a5247e1cec88380a7014a088c309411f800603447458dbf1b16095c6f740d1800a14d429b8cd501a103660018039001a1f0a068c0050a6a14dc66940bb8df60fa205cc40f0271021e29a92230d7d01e67238e330466368a003c5d300050016043800305ca01e405c80870dfa01e40b38005018e001c1a9814b093600561a9800305ca178494082a900ce005205cc167022101e60028087000e0d4c37e80c7088603ec24d814900f2000c172811102c24c3c0814079800a031c37e8087088603ec2108007010e14dc29c8005018e2ff435a80030072382c73f8e47001a012c1988e5b0282432c13c91b51baa05bc0bb8ded25c2368a003c0d1010e1bf400182e5024e001400380d902ce0b8c28b85370a72031c5fe85350a76047c2038079027602e40e5872b10d22dbc05d90928277057486e4079880e14d462d8c55120a241c322913b00f208d401f872a823f057492040d980060b9409380c7088603ec21040d1800e000c28b80870a6e14e400280c717fa1ad401c85350a76382c73f8d091d26012c72d8141069a072c711408782d2021a063c48501b1021e29b8539000a04ec29080d917fa0d4c35a800300721b2c146816502d6034412a810b0dde0f841b784dd0f0203ec24d811f02620524043924f0206031c042871f014e08fa12ac16b01a214dc29c80050276148406c8bfd0d960a341a9800300720b9429a853b01de1bec05c81cb10d20f8406d84dd0936052492784f30f8508fe6bb834d1b1504ee00182e50bc217448f4816b02ca145c00385370a72001429180d917fa14d429d80b9039621a409d804b1d024eac928890a8277036c00182e524de1ad401c87110efe00f415585871ca638dc3178e5c81b704ec0a08db0800f1b2c002c00702ba0012003c6fd047e499400286fd02ca10a406d842f00060b9429a85a1024e058412a8421000d001600286fd047d001613e80050dfa197c215800305ca049c2f1816c84fb1bf400292390cbe10ac00182e5024e437435a8167098507de0fc81f71c6d00160b486fd047e10a40b5924504fa000c28b810f06ca16ac0028e030b2e0faa002c00305ca001493092770a3a49541bc928b1c821cc439086e486cb145c00182e50bc217441cf85a1085e1bf429a856d12b2214c4d789a1120a163c44b4005821e168435a800324c249dc28e80050826395c945838b06c9178e86e90bb0972382c6f6816f1ba91476710851d1c3d176e74985191d2103460068df501a235d22e9c40f082a36ea261c4b90985173600182e50bc2174442845c380062da46358de88b5749ec6ba4517801a145c7014573800614d447f895105e225f22b6c5990d6a000c01c90eb0f861f1470385972231043e087856c84fb15cc13e8e068b43000c19c833b1d0916669349270800f1ad40018e8f1d1236f40038d888b2f000c17292368b0f000c01c87110efe0aac71b8b6f104d160e74485151c1508fe21480dba39208fc06d4573828a050c6fc456d8eee38da048ca7b055a02422adc56112fd155653d89a30b02269a199c06d00d6421204cc0990bd50c661998319232a0f4a2a9cf1d10b23fc22a7c3f923650026004810a86271944189453388ae2fe221cc685087104ce0998aac8477186411d41df8d62077a1ffc45b00a60ffa298c6510caa1172261c0031b7a37b492f8e8e8387070c95e43af94f60ab44aa8959098507561d781d4892f125c5a243af87520ebc79244d18a223f6a022c04b008a13447918f011e3e26fc79344e58b561c721e6c3cd067e1392286cfff0d72400a275ca0d1422286c0468a0a89cb0ce41a0906689bf287c50b84e51429135e53d8b5515f60afc58444d18096011478844c3867e42da250c3f9086d) (ReplayFast.packedGroup 6 0x18630c82c280bf19f41a7405b8cce08e2005c4b7001501260ba818680870fec17d403d887e113a01cc65b083d00de336825c802b4864150400d8cfa18f2005c67b0b35001e2fe8640800b19ec2a44003800a000c17285350a6e14ec003806b00a2014c199800b275a38344db81c9054d002e003804f00be0014199806900a60144021806b00da025c29a85370a7600342aa800b0a3200541b79267038a00e42518407032e00da01cc0050666014c02880030a6a14dc71087910a7e26da00ac00b000e025c006806700da00f400182e50bc2043c00a928105c50056003806900ce01ac03688408017001c04b800501e2002c21f8184801b00140038333009e01346eb81771b49002e002833300a60a34027805f00a2010c01e8003007237547198e7f1d2604d40fd82d10ac202b43824007812e00f4002800305ca001c005812706a64c3c2ae800d02964afa006c03d0016000c172930f000e049c1a98111012e001422184a302920584081400b801a002c04b805b0172001c01e80150885002e02d800b0afa17642e8800d05c618ec06f400d807a025c02d80b902ce110a005c05b000e025c01e80030a7614e403c84070886002c1a980491c1a003408a802f010a48c46c5837d014e1c7c88387950e760184287800d033501860018061026a0bcc6eb82d10eaa3a02024c097001604e41f3400b800e00f403c84430296101c02d8097000a000c29d853900c63834701813906ae02ac405833906ee145c0f9820d1be637e46f88049022a00bc04281671aea0fd40059229054a2912031c03d0886101c00182e50a6e14ec29c808724de3a2c08a802f010a059c6c5830f05a2018c7404087807a110c05581f3041a059c17180870a36058a043c005000614d453d890518aa28f45898b6f054a06e406b8e1e80f3016c0038097000a46a48dc80ab1c1a01e428f8e8a80f3001400183770a36033202dc03d0122110c0b3803d000e0244221814b00b63a4c29a853b039600f400182e51a1e021a02dc03d1c1600340028003007214d429b85af02720d5c0558e470c52202c0f9820d1cb638cc0a0804900b6209c8b892230456343403c405b807a000c19883391cfe016c7444091807a382c0068007012e001429a8537093246a48dc843f01563a4c04880b501060d4c2c140b5800600f40558e93067a00e429b853b0262052c0a48dbd1cb6375407282070a9a09e414081ed1c6502ae00282d4800f025c01e800500060b9432f85350a6e10ac055809101a2044405a80d9098a12dc003922721ba001429a85371a5616442c08d2081b302d404b80050a6e197c01e842b0a6a02ac04880d90c8a16442c08cbb19ad036601e800519ce203c3228cc081a3025c32f803d085602d405cc03d084102d601e8097000a14dc32f842b0a6a02ac0488e0b0a263a3a055c0ab0cbe00f42158097000600e429a85d10a6e3a4c7068e91001a176c19d840f0286331c4ac86451972333c25c84c1087a02d485b8375087e1fc474040b58a6a14ec0f981b501e502ae01e800500060b9405581d1024d02ae00281d10cbe00f421580970842025c002865f007a10ac91c80cd0a6e14d429c8e0b1d1e3a24006814301564abc3f7843f1c6607dc1d740ab812e001453d82ad0cbe00f421580030a6a331c1748e0b1d1e050c40a8e7e812f02ac05a8527000a0ccc029804f0a1200f4001865f0a6a1cdc21580f1012e0f640778573022602e426482f1138902e600e801b000a14d42d389690b02257a04bc0f10cbe00f421580050666014c028804f000619642ec80d924ce02e40688097081e1e443a340b9851a017c00180391d22375c05c8e8081e31cdc002833300a60144027803d0a6e3a4c7198e7f01e2156a05ac0ab007a19642f08663016a1bcc25590cd0f25043e00285350a6e24544878581121903be029804f000a0ccc32f803d08561cdc2b9811300a214dc48a890f021e11a43c840b5815600f400182e5024e013c02680b501de037c1bb815b1c0503be0268053007a000c1728127000a0ccc7458da506ee1f2c47b40b581560134029804f007a196433188cb03aa433449440ab8156149c05585370a72018c2a080ef007a000c1728127000a14d429b80b51c1a380c70083770752308460f85811849037e00285370a6a02cc630819918cd02d62a080ef007a000c17281270156142433185350a72194c08f847b26861bfc203800d0006037c1718377244e37a40b780b481bf1784331803d0956000c172926f024e001429a853701be3a2c0598c41184613d462640df800a000c29a853701be02cc74082d1252e4de4179411f807a000c172812701de150408f85e10cc612ac37f813a823f1784331803d0956000c17281271d163a041bb83a903e1037e00280030a6a14dc1bb80df18c2319c3d781990f2a0cac74040ef807a02ac29b85391c16003408f8063007a000c74483390a1239fc16883a9027a18a437983d301de1ebc3c78505257504f601e8e8907523a4c2848d0900060b44002853515be0c642c08c9e823f000c01e8e89067200342848005007214d429b85af06ae18a4379908501de396c0f9820b028238cc0248507224502ae37f80aa821f001429a853724b5037e1bb83d48157043c02d80ab01be197c01e842b0bc214d42e88539023e059c1eb411f8bc2198c01e84ab000a)))) (q (q (ReplayFast.packedGroup 6 0x4b1440d909127d2295a0b5ccc3164e1bec660868b0cf24c1208cc2c50b7504462798168804f085c1d9401b8036009a077c01b01dd016e00d805a81f7006c0fa40158036005207ac01b0c3d036e00d861a8177006c30a40a9803603d204ec01b0bfd020e00d83da80db006c2da4069803615aa017c01b005d019e00d808280a7145481e405183ae3f62027ca5b20e1013630681d2803b05ec77a401b80a2006c0338053009e116c034806d003a04440fd401d809a0072033c52702d5014616e801c809b13fc279898c803b019c06d801b00a2014c027852708b62624026809d133a0b3c4b9809108d2007204ec0db00a2006c4a68053009e149c22d84f51311019e00d806700da0f9437f80518036019c03683e300a2036c4da809d04e2267204ec05101b626d4167809c80a3036c4da801b00d2019c0298051009e01b405d8839129a0fa41f1857713b60464054845b09c6075407d4119859e046205dc01b00ce01b405d41d589aa267206dc6f70dea036a088c01b00ce01b416783e281f725cc4da8053131203ec18a846720d9036e06d801a813b25cc26289f8803f13240b4401d8dfa27c200dc01f0dee007c04e804f009a0f24498801d0036056487c84ed1251027600f809d09e2263487c850312f1027600f806900a6013c03684e309ea25e4354816b18921bc4251401f8222027400f81d509c626d20eac09d09f6007a088c09d0222007c029804d03f208240b581f70a46075425f84fb12e5082627d898883f3027427a801e8223007c27d89f8813b02744fc8507003d0276029804f022207e4104897312a602741fe896908c61ac446c82bf116508260b5847b050507e600f85070a062622088c01f022207e4277899c83f31424203806900da07e40b581fb813a128a0fcc4ef09d22622088c01f02224b944da898d013a14044bc4111803e044414b899c8223101c0348053009a01b426781d50992141c49086fd18fe4cda010c6052719007e00e801b003e00844a6894703f224c4088892d03f61bfc86441fb83f624a434a860b111a0b6446941fb899e0134027816b220211ec47b89250992027a088c053129a014402786ff127617bc27b892925be05ac4a0846508f61a2c49284bf022233842be8579126d07e6284828283ef11ec0b541f18c1a4e520f6c299235e10d422c868504b107a628384fd1a5d075e28a84d083a3209496241cb8ce619bc5ae41c98cfe4e020e2c1c514f643143e941c589e22c820a0c49117ed035622d853107ee11848c440cf828203543974087810e033a0dac03f0925009e98381e720e6188c1ef821d0646009c30d81250535066609186b1090211720cbc5470b520b3c1854103823a040a0c3ca7b030b0ab40b440a986a602a2079c0f30a5105d62fe81310ebe08920b5c04f229d05a65f18b29199e4bbc249881b212207a41308a59042a16940c6870c82cf1a8c07241638e66056e18284dd2311052e2f8934e82871824224413b988a050c62386f702750526336868b275d050e60c861717820b140038a38827b01d4294413b987a04ec2798c46827704ec5878c45187a1bd46208bc105da4b1455888230de21edc6218c19065e15f42c281b1187d04ee5be8c45161e19e45e093491471000e8cd800281a31a8c34183f701a104e6297869903ae1fe209ac6790ffa421a098c5fd0db9049e30687ea823f421c890845081af0e3c1c380d6822b0b1416681138a0e2a92088c66d1fd103e667785031919033e16380ce80c7195c149404980c6012204cc2e709fe0262079c0750de603cc07c84cf274e34ba07cc4ff01e6133c9a040f381e6136407c8111017212d45f38b8f27d6297207cc0f901e6044426c84db096a044c5c185fb022a2de40188afe822b0234080411389fa32c207cc4cf01e6044426c8533198903ce08884cf09b203e40798113022a0afc27d8b84822b13ec63c411389f62f3a07cc111099e13fc28380f882231be403a40f9877e2f4a03ac6f7099e03e403a93411a5d01d607c84cf02224cd408880f9099e136437e84b500ea141c08982c517a5044e5c8881b20ea487c2838c8e822303e426784d909b612d46298cc5132e266c69485fb0db6208c3db8bf90dfa115c6968279022233cc35881131a4e324c9a7857d03622b5c1368b4882271b6c41087b510461f9433b85fb0a5e1824346858508be3384123935f1f9a07e42378471078e0fb41329288822309e436d881b212220843da87a306022e64994857d0b2a161469381b115ae0b041368267072d043e27e8c2882071a448ec40f989fe136426d80f919d631cc60a814f16e209842048a8c81f3136426d84b501f2040c6378bcd0bde2c5c018c14f0cee098437180311036172c985410381f24274080c4fd17bd03e627e8c7a81e710045f040ab87ee4e3a035c50500d5026628380aa8007000c04c40f180060e6a077c003059103b600187e081cb000c69c40df80060402008c0030021036600180ec81af000c2f540d1800619a2066c12507fd02e6336867719d102d6097812d004601dc05f40ad81f2461c41881288157141463e40978d1a18249f940919ef205fc0bd8ee2810f1b9c1e840858bba0db42b885748093012421d817b1ed501e65ef83bb179901ae2838c8280c7060421d400f801e06340c081951dd1003e031800f1f49018e0ba817f1dd5) (q (ReplayFast.packedGroup 6 0x324427f8cb280cf43c487e809c80971b3c1ad90d90db5011e333826901fe02ea00ccbbb151635a49a48c12800716cc20784151e85000626780010dfe07da000c4cf00024df406f86f70dfe2e2c56f831b10590006880850903fa4df499684cf21e2027406f80f30a52120c24386f701d217742f485d5212e18a436c815d02c204dc05080c900ce454400183df048608b419381a50aae01c400c809b033607bc39d804b008e000409591071f324a54751406781c20914033808703e6027c0738177061a028c1f5409b8c5216bc07e809a81e707f426790970a4e0ff498f845b0bbe03ca0fec629099e07de88080f7250a0ae483c40e58d6203920e0c50d1fc506de2c481b6835b0824089404f8bde013a09ec35706aa04f202ac1c103ee06b43178055208d07de7c48179205907b61a4819503023bc2052cd45014a082a0f0c1050769040e15e810283b30984228821527c906ee12484b2836f167c8c141a382ba0c7a0cfc6290749067613481e083330b3c2a740a3879205dc0ae8415014505de7c98f1502ee3f9a066c02300521ac40664197a51e15ec956857482c709840cf85a4801714b433c82610daa0fbc38b800a82b310943cc87a882a71b540fe40b18c0a02c20a8c68502c504fe339856480bf1be402f412786a2065a087c5c7043104361fb8198802b1b6400a4107893a003a075cd57000a34ba031c65100c5039e74b81911d41037e23d80d481a7037c0ac40a7a20e1f9a052c3f703d901d63148074814708bc79e408b8c1608f2044c46b20b5017e242813c806716240dc820e800b00cc37f8004806712941c04005820200cc0028b6b143e08542f6853d0fda14b45b884bf0dc6206c59286d306be049a002c03307e214f43f6852d0da609840028a8713ce27942fc82151ace12fc371873f0732132c246800b1046208417782070e2e1d6c3b586b704fe44dc01a8276800b00142f6853d00661fb402f80311519017e130836f042a4c2c10a81b90bda09843eb87570ed244f436285bd226e09dc4fb858b0b1a042402f40338a7a0102009c0eb01ce12a2005c26122790016052808b0cfa14f429686d300820fc4002891f123629245e685f90372098410a80330112454c89b8229040a017c00580a702121c7c13b83b50ea21db43b48151224a424438b85450b4a0bac00981a3050a08c4051408984c206e42fc867d0eb21d6c3c6876b1046151413b8415238e31ca02fc21504c206e42fc83f10cfa1c4c38f805f011208a43ac87570ed60dec84882730b4a1adc13f80348147157c0ec40898016029a02fc21504c206e42fc867d076a1a5c0a980a680670fc41a1833d03ee12fc639400b81120d8410b40058a7a01041f880a5011619f417884bd0016142406981b90b1e0f7423a80050fbe00cc05187b9027e30544fb826100be1f6c223883a81a714f402084bd05e217dc1ae80a5011619f4431886701a62a32005c00b14fe138c52a400b837217dc2c7800b1a8d034e3718e871046208489287a70f461c641c292d3027e06dc044834101a6445a052c0a5021d00c625f8030814b13e411084bd011619f41ae810d076e06ec31483f108e61194052813d2269029636983f108f212f4239867d06ba043406983c3067e1a9c3eb870b1eaa1f7c3dc841b027e0bc4083808907760edc190852d08ee1efc3e0879b220e02940ce871704c6087c18e82d712961c0a10fc6a70fae17b410f419d8d4e11dc3e387d70bda18a432383b9033a1a7c10fc609259e087c998419d88ca0a740ce813d136508860dd85ed011619f467584c11722208c3db934f18f506ee04581bb02d633ac260873f14b906ee0dd808b18e612fc3ae41bb81161a9c23c87d70e163d5425e83f108e60d7433e810d0a220cfc069822116d21c943d081ba8443022c25e86a70f1a20848e393a6811714f458b8b3106ba12f43f683f10466142404584790d4e11cc08680d30fae1f7c232833f076e1c2c3dc8f55083604fc9b187310f3e06840ddc4fd07a50686314813c81172c5c1198b310116208c36d8b7081172cc42fb84bd05e20d7489287a70e320dfc8ee820101a60d040dd808b044248940d041bb96620bc42fb87a723ba0d7425e837f01a6142429e87ed114a22a4296865d07060eb48918b71027e1e8c8cc413f87e212f4178841b027e105a0d0c1a1044206ea119c80316a9085e1f8821504c20ed415b87870f1244943e6907f082a12a2104c209042e4ecc5f784e917b9085e10486f71805082637b821704121bd4263821704660f0c9d986f117da091c10e4233842e4ecc5f5421da5f62ce210bc6f709da140c5ea420d8cf219b40e2420b828e46d4097812d0a5610dc21a802b00fe46c2104d3b317d102c626d8083099a4e3418180b100cd044e0898aa709e22a92089c1130dee2ab20fdc4d921c107e632892c683ef19ec8ae841683ab0ef45bd416b83aa30ec37b816a83eb1a4c16c41d7858a001a0bdcc3502f630ec0eac507182d05ee379816b82d213c460b411197c205ac0888cc519862c9c37a8cbf258a206c848817b0b4a295a0bdcb2702d62f846618111198a1bd465f92c5058205ec562416b82d61bdc662416b82d62f820e9c6ff00e905ee0888cc514ae1bc440d909110461edc0b485ef198231d45a1817b171a46fc5f0417b8afa16140d88cbc82d7330c0b58cbf164e) (ReplayFast.packedGroup 6 0x13144168b6b04c219dc0ef8a87042a45bc40d9091279d077e0e981bf03220354262882d04c219dc2468a8683a713cc06a41bf905a06fc35491c301aa13c40c884c5163e09b455e41bf81aa06de27681b389e2320206ac1b701aa01aa0bbd30320e6079c1e7862302ed03560db80d5036613fc5b541b3832206dc01884ff181d00c60a7803104c217042df82b70f164c8206ac1b70366077c6948b6b01aa440460781bf03a631ba0efc1e3105a0b140ef41e38a0e2c7a0efc1b303a6077c88085071845077e5368261272e06420e9c261032219dc26483ab091a05349968a6c839b4cd469441b78dee06ce20381870de235045a781cd17fd066e2818c96832f1a042ce92e72656173c9b84191a7fa34fc37b8d670a0e32aa0bbd18f005a195c145931c82a31ac40ef846306460a52098c68b0d2a0412075cd57151a06e45b840bb8d0203aa05cc65b0ca247ec189406b97b2159a033c42d030d00660a880bb19d235a405c86ff15be17bc0358c130d9e2a2c10a81311042071413083b3029a00640bb8d2d00ce041485081c91abd05de5458c131ad2071437f8adf0bde08540a783b2803335a405d80b90031054637f8adf00c22a2a05dcd690dfe2b7c60981c501760bb457740bb982635a437f8adf038a4b1441187b71036098410684070bde1b3c4f7817717762a2c10a803f055e35540cb92cf1abe1abc31181b10afa02ec0c88c70817714240a880ba832f05341ac87fb1a5a0d7c658417782ee2a2a0c8c14b196105de6098d6901d308349a440a389a6028c03940ada16603a405641758bd200a401685c90a96021209bc5dd0bd21ac4231845d09060b7c94e8b50821b2d4c54a8b0916aa20f450b40e198ca02fa053c061151228140868a3280d7074c3804061826e05dc2f980611ad207149e68c1280c301ac2f980a7182213cc27f806114f634ac1ac90f0814f0b340e286d10426183c12585f3210e19e497f882325fa05d43ad87630f6e190c34981b3044e08ec183863501c2029a0bbc113026e2bbc09a8aec826f04dc37b8a7b09e22afa053d2c1014e0a4209bc13704961bdc53d85f3038a304496288230f6e07c45ed4137821a071416085a50f0e1d8c8de8cae826b182c0eb41059a2229940828d1317da075c0828d130c2e320a095c2c52319041608281178dee29ea086c2ed038904162788c8282030ff403690fd0955005e5df80170a0e2f3200bc0170276140c5df40ff89da04ea00bc017178613f45df40178dea2f2400b90f1178a13c45df40d580ce000200bc0170dee035407ec6f1030d035637b80170bba13c45ee8bcf1d1a16c441086f116e61ed45ed8b01226a122a00bc6f701fe0d9c2ee8bd501fa134c00b85b1014b029406a40ff89e232a42768bd081fb140c2788be8813f027c00040139826303c0098b78804700ac0118125052903b611b8116819b45346a3401f8712317400f8d46803b064400e403797e2305407680fd180a00dc5f384bf09922fe48808bcc806f2f7c07680fd180a12d431486b517e2305423d80ff179a13045fc803721e21ac404f836b021a1f2406688310d0a07ec2ef90ab072a021207fc0fd180a30545f8916918162c2c08f8a3481fb305425d84c5098e2fe45f382cf179903b635a86290e0230543368b9110421ed441187b70fca2f7c3068bf102022fe41fe800122021ac45e6883f0296358c59c857d036204ca01bcb79006e2f9c009c013161500de5f88037226a000427e8bf8806f101c5f886b5182a04045fc93a101da2f3408986db0992208c4108ce10f6e1ed459c8bdf029615f40d88b79091600da076cbf1182a4e845e686db10461edc5ef93451469004e60a85ef0c5219e400984b509ba108c26c84d317222f346028bf910462084076835d0f4e1ed407e837f09164c0408282e508ca10e46054013802603f614f825f01f9004e60a801308ca03fc2454013820a30542f78691053e19e421a82e500262f3418281b71815004e60a86791cb21dbc082843505ca101c60a85ef0d2219e44778e59027e208c410881b072208043d387b50e1616242458c0b0d0a12845fc835d09824b4c00983c7251903fe0f5880c801734f46028d4719f634d45aa8699001503f660a8a35026a2c2a07dc12507fa12cc87e81ba812f1f648ba8048806f025c0c3803709e22c0201bc1c5006e025c0c3808d09e22bca07bc4e7030d025e0e280f70dee025a01bcb2f038a2bd45818037269213aa07bc0f701f6141458240fb89fe125c00084f3030d03de0e282bf01ee13fc24b800109e62bea07bc6e7038a025c15f8af7038a0afc2808af2812f2c2c57f808d1661023e0478a270dee28ac07b808f144e000404b40f78a0a288a04bca2509fa2882047c4f1144101963da87b70fca17f410a870d0d9e1824346858502864b3c8e9809726be1aec3b2825104a60b4c04784a7066a05141b1806481771a1405d40f3a29a351c2768d1480a713fc59f405180a2144c02940ed8f662f32073c42716a9039626980ed04d609a407d40c981921e72070c2130eb61af411340df81b603b205ec167017a055c06d40c9837217e433e821504c21e1c3c291250eb61dac83f9153226e09ec13b833d040600d205dc74b0ee6065a051c15d0959028610d93d2813f03dc02380e48137187439c81e30b71000e00185b31fea104479f408783d2))) (q (q (ReplayFast.packedGroup 6 0x1bdc032805500cf33e42818c9a80cb1bdc00f801100aa042c0328bef16ee04743788c1108d64adc03d40658dee4adc37886f7003e0154008810b00ca01ec03384d30416142c7cf407b9f3a127405a8fbf1ffe05c479440658022042c032905b00ef05e47ff4065823600440328b9516760af4244904280cb01942358bb8803f1bdc00f407380e613d42708c9a80e733e42718c8480af2b3c27c8ad480ab1bdc69b801f808e13f40d94017802e007c8d18c5a803f005c0008c5109fa309a00bc01f0dee015458b801704c219e402a800118a6053c1578a48803f015c00b801f00aa292458b82150bde4b14038c3b31036424402fc18d0b49007e0a8805500be314c00b8c710cda01c400f8b1704c229243b882ae80e3005c02a8c71162e292433686df1036424413091a5031a123202fc05509ce317202bc05709ce13f460e405780ae005c0358b1100be2dfc33c93491475017e58882ed267e2aca02bc05702d603ec07f805e80cb0af408e8f9480bf005c035805702d62c4c269801102761bc453d8309009e0bb44108c57156a1dd40ef81031701015e20380fd09e201ac276813b0d52470c2f78017161a4f34557405580ae1bf402b80f90002005c02a84ff058a0524627405789e64ee202ac055000213fc628405589e6316a023c111192101162f98c15177a32cc24787d080773b0c11190188073002487b4029a7aa3012012ca7d15c22d4c8998d32802300449d0801121a600441db806b021613549788403059e0d9c0b0833707420e740c38127092900460358029002212d43788843004a01ac1e183bd184e11f441087b50c724bec610402589a60092014c06b0e9e01ac01d81930bde1bc4001881b212203f426983f910de074c8d2401180d60f0c1de8c270e9e19e49f0806b07860ef461385ef11ea23c400880250076098496293cd1046208440d87e900520af40db86f103be210c51b8065184100a603583c3077a309c01d92c5103642442d2886e804b05a41e1816a8023101c9f080fd00d613b40cc4003841a1b72000c00300021ac436c84cf013a43c484b809f008e17a42ee80f9002203440fd847b0d0a20c42ef819b0b91004607c800321e21754267809f265a027488080010d62009409180110d0e05d405681db051e04f42ab4025899e027c878809d07fa00049be81368023000c0008123013a00a42678047212e43c41fe86d900be03c416d80730bbd000e008809d004a000c061801c8023133c01c809d004a02fc06e8529043600a437e80cb22c61774008804721fe090a008c039013a009405f86fd01f200441ef818e8023133c01c809d004a02fc06e85290dfa032c8b185dd0baa20bc16780f9080e1bdc84b807b064a0314907800304361b6428480a104860f7c0d286b302ba01540ff8b37002201c4022844d01c5011605982bb034e18bc948886480730074001c147013a00a4094812f20aa02740128077017e133c84b807f064a14a406a827900fa1bdc36c85090dfa03e496b90d30caa196c01c819d034a06ac0f2814102b6035c06c84e50ab205fc02281ed014e000c0c180cf0b260ac40be80568007000c127883282ff3d4c66a8f1302fe3f9209ec13d02b5072e9238bf2837f2cec2358b52836f07545c041118dee139c64d40f78dee03dc0888c910dee06ce2788d1c82231bdc0748111036644d40c384c519c24bec64541b38dee13c40c34117a79a0712074c0e909ce045a074c1b317ea29bc03080e9267e2e6a0d9ccaf09fa34aa0c0c049016a003a0b7cfaf1f8e05bc7c0401d8302007476f817f1ee9066e0e3819a832b30145d4934914fd013e3048585009d060600e8181032a3b5a09bc1370d0d06be6a38b5514fe0e6469a41a987f2028a009c629002504f6314813c833718a475441998c52127a0c9c629278d0646314907c831f18a4116406b8dea01aa0bdd38900d5056e31485b682a31bec03541418c52189a095c6290b5d03e637f806a81db063c2a940d5a12e0662052c68502b500760c9801c810b19b40e5405b89b20502011c6b10045011e023805a80e742b4042406b80e601ac05284fd1959029603584a50dee03b2039c4ff00d701ac0528bff00d601cc06a8adf032219b49a48a78814b01ac052819b036501ae37b806a81ab1bc4035c06b014b02940db81cd014b01cc07c82790002035405281bf02d1029603980f904f20004052847f15be09e417b84f3242d029613c82cf09a6029207cc0f901f7134c9f040f984f2000406a816903222f9435491c315921bc407c814d25e22cac17f826c81f3064456f80d517ca1aa48e18ac904f200040b487d521f620948db93a102f501ce07c81e301f62e2c35884d300e61bf4417847b21e207ec04e809f008e444c2f485dd25f20d1c94e81af0d0a3aa2039c4d327c21c0426983fd01ca11fc0ae807281f72e2c06a8be516560ff40c890d327ae05ec2fd81510256053407d80c3001d04ae0c885fb04c219e406a812b01aa1bdc0d4415181aa2cac35883fd009248040a681e90dee4cfc37891b902a107a60c882610cf20354095c12b19c9078e0e681b78dee08dc68c40f9836e03e20cdc4ed033506de0db86f700d5077e83981b11d060e341a5814705c106de0db819101aa05a41fc8b4f17fe0984269867914f20abc0e9c14d095906fe2798ce481ab074c0df819101aa) (ReplayFast.packedGroup 6 0xac30592cd009207d453b4049806600ec00e81510bde19e401586dd103642449f44047803a00cc0a885ef007619e401586dd103642445fd93e90d7d00ee00e803302a200ac3058b0903ae285a015c00916aa00240158d1f180a007401d803102d100ee004801d004e00cc69a8c0502a24b14411802b1a3e17bc352803b15c64b340ce8d3d08aa29fc297860906d2005a01dc0090066301401d801c805700246028b55003a00cc0a8802b05da2b8a015c00916aa0024013803302a234d49668d3d0c1214bc00e8c0514fe08542f786cf04c24b141d98821029a03940b481c919f6114c015403b85da0542015c02b002d00ce004818700662d546028261003a29ec3368a7f210e0854157881b029a42448e6934b1a3d00ce004801d14f619b4345803b0bfa1b7440d9075212200cc08693e91eae044a019c0090066009c023810102b1011e023801d007617f453d866d0dba206c84893e900a500ce0c384d3008e012401d80270066012c30586170c2205ec64a404b83ae0072024c4b5003a29ec345866d0092192432581150aa1012601d8a7b030e137400b84d3003a17f433686dd1046012441e8215078a2ae2024c06502262fcc30c865c808f062c5f9403b94f61a2c00e866d142e4c14518403397f62d2c130801d14f61a2c3368118804f007401380328073097c14f86910ed61dd409f8275051206f41434033806629ec004866d032900ce00484d7001229ec345866d0052098420585ba805300240144027804e0072012c3f9004900ae0258c9c804f00240138b5514fe0544602802b0b4a43ec0e8402b8012102a013c009004e0544305802b0cf2102c68b402b942e0ec45844027811e00240a88ba90c16075c5ba40258112028a010ca4d0a02298200ec0092779005630b8b1c8013002403540118c9a4732004c6f70022002400a80210de2061c97d801d0d5202ac8e186ed018242cc2e7818f22d5007600480210de21b5c0088015030e1a1400e804900f64cfc04b401d812a05940ae801c8043005401086f114f5008601086bf002a29f45188a17001206142c482ed083a280417280b92385008600a80090de2061c53d80250ca2196c35586a901720b94010814d009204b40978d4500fe00ac9c54025802a004437892fb110e29ec8e187f3012e00940568568804300841848c0316a6076469940219046206c89290910ade2fec8d28b4a803b0a6425080d2802b1bc40088015003a067c97080dd01c2012200ec0150012004419b809702ca4cfc0c04015801234dc27880210bde000c40d909109ce2c6c5e98a4b237e4fc45c3933f156d004637880151a6e03dc00a800f02ba059400886f70de200e400e402181d21b9c00f8047013e03dc052860d077a29c45a380850065005600a800e803b46bc34292fb0255005600886f125f6007405391da8023003c02b86f10dee00540c384d314f60044013803902ba10d4250918f0d0a106442e80ed093a476c13c8063033e4a3c0e0905304de060c820401580ae009c37b86f10dce0084028801f06ce005401d842d037e11ac952915517de05340ec8d028077015c01086f70022009c378803900750056373801f06ce135403081c51822189490c8245048200540d5814d02c201a48d283a30f0e0b9417e912520fe354a028c02100ae009c276806e807705cc0488161093a476c355807d033e0a3c01d805080df1bc437b8011020a013c10e86f70de204142f98003103642444118763041a00e4059934915ee4cfc58c91bd1525008637b80570022009c37880210bde08342768105145e284c02782ed14c627f40d8846d011e084498640218dee1bc401c86e7003e2a2453384d508d605cc0488a5302c2476c037819f00421afa02bc0270dee015c03984ed09ce297a039ca6109f229aa02bc6f101d2009c37b80390be6015c001881b212201cc0508b3501662fa2050c0730be61bc402b80031036424407480270dee00e405080b309ce2cca050c073004e13c45e840738de2015c07480270dee00e403984ed0be6000c40d9091014202cc0e540a1952a2cfc15a8b0880e717cc37880570006206c84888230fca083407480270dee00e436b86252432090405a81cf251e02842359367166e01cc5848b4d269206c457d4073823e02cc5fd40578de203a401386f700721b5c0f680570c4a486412081cf016a06fc0398bef08d6300a05ac17301de0242039c0b30f0e1e143f2877526ce01cc6788d25020606c45ce40578496015a013c027016a07b2013c6f7004e28b42788a30804f34dc37b93b3016e009c04f8a7c804f053c2f784e7142e009c50040b794e2285417689fe816b4ecc05640b393b202d477e8ef30d723be2056c24b0be634dc37b8113042a02b40598ad109e22ada05ac5a503124692059c4e7029e0ecc54a40ad8dee1b9c00f8ae12742027c56a40a780fe01f40ad40a1830e139c1e540338066348204fc4a509c6011a04ec08902160262044c10b0002056203dc0b5020d01de3408bd680cb044c1098a3080871354876804302ae037a02ac6830175007e02a801f1cd5015600f8d47003e0004043401f80aa1bdc03380650dee007c00880550216005c5f781ad04121bc460892b717ba11ac05b905b00ee3ca43ec8f9c80cb1bdc00f801100ca015495b933f02161bc42788c85158232bc160808880cb)) (q (ReplayFast.packedGroup 6 0x8c00b8001006613e401b835d0982396440d90911046053c15a810f0022014c2e2911c8047021c3368e591036424483a800f0bde035c000802d0afa16240179155006600c40148023279a009a019c00f010e17bc04b8055279a027a018c4fd007602aa016c0d7010e003c000866d1cb2206c8489075005a00cc2b4860f0226028c0118031012900ce007808701ba033c019803b80620ad4051403380a2092c02a402d805a18143429169060a460404e805b012500b6064802d019e15a2016c66d1cb2206c8488823224a17bc0168053279a015a017c03b00564f34021400f810e035c00c866d0456003c00b8e59104620843db87b5005e03140238057006601243468585009e050c9af82f5078e0f040a282a322ed00ce0d8857d0296001a017c0170cda3964411881b21221edc019802f036215f40a580ab042a004400080888023053c008866a8067005c3368e5910461f9440d9091006620843da82790a1214bc304804f02864d7c128824100ea017403c83c7223a0dc41b98eaf13b243a2019c1cf03ce4d9c024802f80c24f4459c400f81ae0064043820d1cb2208c892800f005e017c0618451008500be06b8019001e00fc043820d1cb2206c84888210f6a208c892802f00660104402803d009500fe2be81b101b100f605a8451007d00ce06b80870032083472c8823224a206c848800f005e02744108033005a021c1068e591036424441187e501ae136c87681df029a469405a802b00c64304030403389b6015c02586bf0d1e13e42b7837b00a20b941f683670962464c02d91db03f100be284843f000200b400380c5008e013400d8048805b0854016826108a24734019402d812e00ac0408062801f181406b84db007a00048b480592176048c092802f010600b444c80f52566003a02cc605071a0162017c6b1000242ec091812501060674017408389b602bc905816d01063034218403d81ae021c106860509b605dc3f88091007a0162049c083034102463b9865505f101660fc8059251e064201ec4db02ee396441187e5028e024401e80af02da055c04c403d833a036c14981cf03ba00bc9b38121016602dc058803c8123024c72c88210f6a208c3db84db0bde1a2400093330b0a024427e80b2810f035c000808680734c04339803880ab2b4c04a8115243d00260048054808b002402240dd80120b2a009c00900250366004932681af002487b40d5801203aa00cc009003100de004803681a7002407940d180120562043c009010d022e004808a800b00240024079801201e2067c009026503360048778819700241c940938012024a020c009008100f6004803c81930024225409980120262062c00910c5030e0048a34818300244fb40bf8012355a05dc00913e502e60048afe816f002468540b580122cf2059c009194d02b60048ac2815700245ef40a780122bba052c0091825028e0048a9a814300245bc409f80122fe204bc009169102560048ad68123002469340898012324a042c00919d501fe0048bbc80fb0024578407b80123452039c009182901be0048d6080db0024659406b80122a32033c0091a5d01960048b7080c70024592406180122d9a02fc0091615015e0048a1e80a700245044051801229ca025c00914d101260048a84808f002443340438012302a01fc0091a0900ee0048ae680670024691402b80122d7a014c0091661009e0048be680470024566402189e6000a005c00309e600240058679210e206c848801d17be098402f82ae803b13c4001400b800613c4005401588fe010a005c00909e62952003c00914a9000e00483810012001c0668009005600a4005815125ca009c2fa8003002a26cc01f8a7e802b009c2fa802900160544001881b212241d40158261000e04c4162874280170024014800b002a2d545a98135142d00560038067001200a4130802714f6162433785ed000e1b542968003023e208453f8a610f6a1a2c22082f48017001c04e81a902d2008c0b48029004e00540158261003a44f484893f100420024014802704c244f484880070a7a29fc0058ae30b1e46943118017029a0d140544023804e14f40e380150056007401184048057002400380e6803b009c0dc801c8047009c178801709aa005433d8029000e008c8ce901f1042104c3b593ef2735008e203840f082a3d2485d815d02dd00863058029004e19ec0038015058a4ebc0eb869514c100760048007004229fa00ac009019a001e00483fd0052009c29e8015030e05a40c286a3003a09e40a880330076008c0ce84b509aa005c17881af058a182c0158b53000e285a015c02904c200ac159814d037500ce0048029021a00cc01585a527e22802015c02921f600ac01389af019229f201dc01d002a061c351819d00d900ce004811502bd00ae41286db21a6005a00ec0090052102c00a818502d2009c00e8033005622ec57d808f01924fa2015c029002a05a400e80270cf600aa019c009004e2d540b18a7e805700248448194802b1b64013853d09a6005435180d108fe0c7c34184330d9a0d442d1815d2549005600484070052009c00a89b31a8e2d5453f85f5036900560138a7b0cde1a2c16293bb0bea16ec97e82610029009e01593d5003a00cc0a885ef007619e401586dd10364244126802727d22802013c033008e007401381510076) (ReplayFast.packedGroup 5 0xa03e40008003004213c403180070156421c2fe821500e1000600184f300da0024000801c8013019c27e806c800b0064005800900ce0014007800d004a0212006c00b003201cc0358011003e00240338065000a01ec1f7800d00de004c3ac8785081a16948d2807d029a188c05485d7260e0af403f40138032002c032806b000a01ec008807307de003403782150a7a0354130867d0bda14b4060800f0d6a1e343b581530b7a09dc13d807f0afa162c2c68035036244dc03e875721224fc2004c00b00320194035800b003201cc0088019001e002c2528009000a01ec1f9867d0a5a004c3c681530b7a01fc2be809d2171004e10a82610f0a4732002c00b003201cc00980670022053c002800b003201cc00a800f00260024008847f07ee47b403281e100d500560058019003d004e0058019003e002c00c806b00160064039801300fe0af4000800300da0ef4045845302ae05540a680110bda1fdc3c387630f6e46f403e8631002214f400580190afa026c066401388a60534005801900e600442f6853d018202ec00786b504f20054032808504c219fc03580d5042a0ed415b81090f0e1e14892875b0ed6150c112913704f6162c86540118032002c00f80bf00221d2c04280650cfe01cc130800f032e01bc30292e70afa1b54009807b027201b2009c00b0032007c00780bf0c0a0044973857d0d0244ac03580130006139c03384d5017a114c0a680448023003c00891910dfa002c00c800f017e1a04001801702ce139c03340178016034a008c00f0dfa006400580bf003e003c2d6868103861dcc00184e700ce13541b38069095d002e00786fd0006006400585ef09e2008a005c0130006004400c800b09ce025a008c00f0052031c00c85ef0002000c00b86e10022208c3db800b00c60cbc00d857d00c201dc2bf802a802f00a400080030032003c25a84c7002e4bc40d180268023000400c85ef0dc2206c84880108053004c068401180160042013c509098a002c014402380c602ac9e680ac803313cc00786fd0005004e37e800f801e004c00c808701ae1cb490f8507058a13fc0008bd28027003c305808701ae004c0eb800109fe2fd2009c019001e021c51982c500250066106808680271cb400780d70a0e487c27f8001191d003e0078087041a004c02f80b92692015a009c00f01ae0064043820d1cb2208440d87b52122008c9e880a10026122c0138469006d008e3da80c30196023c04680388023017c05c91bf00ad003e04385ef001e00440528117014d0046043866d001e035c72c881b20ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27695 : (runProg 6 (evenMask 217) (s27695,get4 s27695 0) p27695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h94 h96 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27695 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R Z7475 u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z5066 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R Z5569 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2780 117),(R Z6322 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1349,(R Z5182 u86 86),Z1349,Z1349⟩,⟨Z2272,(R Z5721 u103 103),Z2272,Z2272⟩,⟨(R u121 Z2974 121),Z6646,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1749,(R (R (R Z5329 u90 90) u93 93) u103 103),Z1749,Z1749⟩,⟨(R u47 Z2418 47),Z5804,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z6952,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4608,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1947,Z5447,Z1947,Z1947⟩,⟨Z2668,Z5998,Z2668,Z2668⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R (R Z7567 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5091 u86 86) u103 103),Z1082,Z1082⟩,⟨Z2166,(R Z5658 u103 103),Z2166,Z2166⟩,⟨(R u117 Z2843 117),Z6382,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R (R Z4305 u90 90) u126 126),Z228,Z228⟩,⟨Z1404,(R Z5220 u126 126),Z1404,Z1404⟩,⟨Z2293,(R Z5740 u103 103),Z2293,Z2293⟩,⟨(R u121 Z3027 121),(R Z6755 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z522,Z4512,Z522,Z522⟩,⟨Z1799,(R (R Z5370 u90 90) u103 103),Z1799,Z1799⟩,⟨Z2491,(R Z5826 u126 126),Z2491,Z2491⟩,⟨Z3376,Z7014,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,Z5489,Z1974,Z1974⟩,⟨Z2697,Z6082,Z2697,Z2697⟩,⟨Z3651,Z7281,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4130 u86 86),(R Z7676 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5133 u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u47 Z2190 47),Z5676,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z2918 57),(R Z6470 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4354,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u15 Z1567 15),(R (R Z5266 u103 103) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2356,Z5765,Z2356,Z2356⟩,⟨(R u128 Z3083 128),Z6861,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4544 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1837 4),(R Z5392 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z5849,Z2581,Z2581⟩,⟨Z3477,(R Z7076 u80 80),Z3477,Z3477⟩⟩,⟨⟨Z890,(R Z4685 u126 126),Z890,Z890⟩,⟨Z2042,(R Z5523 u93 93),Z2042,Z2042⟩,⟨(R u53 Z2725 53),(R Z6174 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3726,Z7386,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4182 u86 86) u126 126),Z7801,(R u4 Z156 4)⟩,⟨(R u57 Z1242 57),(R Z5158 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),Z5694,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2940 121),(R Z6574 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z4397 u93 93),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u65 Z1700 65),(R Z5296 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u47 Z2402 47),Z5783,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6911,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4570,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u53 Z1891 53),(R Z5408 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,(R Z5868 u126 126),Z2623,Z2623⟩,⟨Z3538,Z7148,Z3538,Z3538⟩⟩,⟨⟨Z954,Z4717,Z954,Z954⟩,⟨(R Z2077 u103 103),(R Z5543 u93 93),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2747 117),(R Z6250 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3784,(R (R (R Z7435 u80 80) u92 92) u95 95),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3856,(R (R Z7501 u88 88) u92 92),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z5072 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2137,(R (R Z5575 u93 93) u126 126),Z2137,Z2137⟩,⟨(R u53 Z2807 53),(R Z6333 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4266 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1364,(R (R Z5190 u86 86) u126 126),Z1364,Z1364⟩,⟨Z2276,(R Z5725 u103 103),Z2276,Z2276⟩,⟨Z2999,Z6658,Z2999,Z2999⟩⟩,⟨⟨Z456,Z4490,Z456,Z456⟩,⟨Z1761,(R (R Z5333 u90 90) u93 93),Z1761,Z1761⟩,⟨Z2454,Z5808,Z2454,Z2454⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z719 15),Z4620,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1952,(R Z5457 u103 103),Z1952,Z1952⟩,⟨Z2677,Z6014,Z2677,Z2677⟩,⟨Z3595,(R (R Z7227 u88 88) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7606,(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),(R (R Z5100 u86 86) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2175,(R Z5662 u103 103),Z2175,Z2175⟩,⟨Z2859,(R Z6406 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z251,(R Z4311 u90 90),Z251,Z251⟩,⟨(R Z1419 u32 32),(R Z5231 u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,(R Z5747 u103 103),Z2320,Z2320⟩,⟨(R u121 Z3037 121),(R (R Z6784 u80 80) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4520 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1815,(R Z5375 u90 90),Z1815,Z1815⟩,⟨(R (R Z2502 u80 80) u111 111),Z5834,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4658,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u47 Z1982 47),Z5493,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2705,Z6106,Z2705,Z2705⟩,⟨Z3677,(R Z7302 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4146 u86 86) u103 103),(R Z7707 u92 92),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1181 u95 95),(R Z5137 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u47 Z2196 47),Z5680,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2926 57),(R Z6486 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4366,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1571,Z5273,Z1571,Z1571⟩,⟨Z2365,Z5769,Z2365,Z2365⟩,⟨(R u128 Z3090 128),Z6874,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4550 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1853 68),(R Z5396 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,Z5854,Z2600,Z2600⟩,⟨Z3493,Z7090,Z3493,Z3493⟩⟩,⟨⟨(R Z914 u90 90),Z4692,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2050,(R Z5528 u93 93),Z2050,Z2050⟩,⟨(R u53 Z2732 53),(R Z6190 u92 92),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3733,(R Z7409 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4190 u90 90),Z7819,(R u68 Z161 68)⟩,⟨(R u121 Z1276 121),(R Z5164 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z5699,Z2245,Z2245⟩,⟨(R u121 Z2945 121),(R Z6582 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4413 u93 93) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1718,(R Z5305 u126 126),Z1718,Z1718⟩,⟨(R u47 Z2406 47),Z5787,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3233 u64 64),(R Z6917 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4580,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u117 Z1907 117),(R Z5412 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2637,(R Z5872 u126 126),Z2637,Z2637⟩,⟨Z3563,(R Z7176 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z964,(R Z4722 u126 126),Z964,Z964⟩,⟨(R Z2081 u103 103),(R Z5552 u93 93),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2751 117),Z6270,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3799,(R (R Z7454 u80 80) u95 95),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7516 u92 92),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5078 u86 86) u90 90),Z1023,Z1023⟩,⟨Z2149,(R (R Z5584 u93 93) u126 126),Z2149,Z2149⟩,⟨(R u53 Z2817 53),Z6350,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4278 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5198 u90 90),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2281,(R (R Z5730 u103 103) u126 126),Z2281,Z2281⟩,⟨(R u57 Z3003 57),Z6682,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4498,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1765,(R Z5355 u90 90),Z1765,Z1765⟩,⟨(R u47 Z2459 47),(R Z5814 u126 126),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3352,(R Z6985 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4634,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1963,Z5474,Z1963,Z1963⟩,⟨Z2681,(R Z6042 u80 80),Z2681,Z2681⟩,⟨Z3629,(R Z7246 u92 92),Z3629,Z3629⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R Z7641 u88 88) u92 92),Z35⟩,⟨Z1134,(R (R Z5108 u86 86) u93 93),Z1134,Z1134⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨(R Z2880 u64 64),Z6430,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4330,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1469 u30 30),Z5249,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,(R Z5751 u103 103),Z2346,Z2346⟩,⟨(R u121 Z3041 121),(R Z6791 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z546,(R Z4528 u103 103),Z546,Z546⟩,⟨(R u4 Z1822 4),(R Z5381 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5838,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R Z7044 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨Z1990,Z5500,Z1990,Z1990⟩,⟨Z2714,(R Z6126 u92 92),Z2714,Z2714⟩,⟨Z3692,(R (R Z7332 u88 88) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4162 u86 86),(R Z7719 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1195,(R (R Z5145 u86 86) u103 103),Z1195,Z1195⟩,⟨Z2219,(R Z5685 u126 126),Z2219,Z2219⟩,⟨(R u121 Z2930 121),(R Z6506 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4378 u93 93) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2379,Z5774,Z2379,Z2379⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6889 u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z618,Z4556,Z618,Z618⟩,⟨(R u68 Z1860 68),(R Z5400 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2606,Z5859,Z2606,Z2606⟩,⟨Z3501,(R Z7116 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z935,(R Z4702 u126 126),Z935,Z935⟩,⟨Z2054,(R (R Z5533 u93 93) u103 103),Z2054,Z2054⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R Z7417 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4214,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1308,(R (R Z5170 u86 86) u126 126),Z1308,Z1308⟩,⟨Z2258,Z5706,Z2258,Z2258⟩,⟨(R u57 Z2949 57),Z6602,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4469 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,(R Z5312 u126 126),Z1729,Z1729⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5794 u126 126),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z6934 u80 80) u88 88),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4587,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1926,(R (R Z5417 u90 90) u126 126),Z1926,Z1926⟩,⟨Z2649,Z5962,Z2649,Z2649⟩,⟨Z3572,(R (R Z7190 u80 80) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z969,Z4728,Z969,Z969⟩,⟨(R u57 Z2089 57),(R Z5558 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2756 53),(R Z6294 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3823,(R (R Z7459 u80 80) u95 95),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7552,(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),(R (R Z5082 u86 86) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2159,(R Z5654 u103 103),Z2159,Z2159⟩,⟨(R u53 Z2821 53),Z6370,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4290 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5205 u90 90),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2289,(R Z5735 u103 103),Z2289,Z2289⟩,⟨(R u57 Z3013 57),Z6725,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4506 u126 126),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1788,(R (R Z5364 u90 90) u103 103),Z1788,Z1788⟩,⟨Z2467,Z5819,Z2467,Z2467⟩,⟨Z3359,(R Z7004 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4646,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1968,Z5481,Z1968,Z1968⟩,⟨Z2692,Z6070,Z2692,Z2692⟩,⟨Z3641,Z7265,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3943,(R Z7663 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z5129 u86 86),Z1151,Z1151⟩,⟨Z2186,(R Z5670 u126 126),Z2186,Z2186⟩,⟨(R u128 Z2902 128),(R (R Z6458 u88 88) u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z304,Z4342,Z304,Z304⟩,⟨Z1473,(R Z5261 u103 103),Z1473,Z1473⟩,⟨Z2350,Z5761,Z2350,Z2350⟩,⟨Z3072,(R Z6831 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),(R Z4538 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1831 4),(R Z5386 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5844,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z7070 u80 80) u88 88),Z3428,Z3428⟩⟩,⟨⟨Z882,Z4678,Z882,Z882⟩,⟨Z2032,(R Z5506 u126 126),Z2032,Z2032⟩,⟨Z2718,Z6146,Z2718,Z2718⟩,⟨Z3710,(R Z7347 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4174 u86 86),(R Z7776 u95 95),(R u4 Z151 4)⟩,⟨(R Z1207 u32 32),(R Z5150 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2236 u111 111),Z5690,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2936 121),(R Z6517 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4384 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2387 78),Z5778,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6903,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4563,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1871,(R Z5404 u90 90),Z1871,Z1871⟩,⟨Z2610,(R Z5864 u126 126),Z2610,Z2610⟩,⟨Z3530,(R Z7126 u92 92),Z3530,Z3530⟩⟩,⟨⟨Z942,Z4707,Z942,Z942⟩,⟨Z2070,(R (R Z5538 u93 93) u103 103),Z2070,Z2070⟩,⟨(R u117 Z2742 117),(R Z6234 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R (R Z7428 u80 80) u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4230,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1341,(R Z5174 u86 86),Z1341,Z1341⟩,⟨Z2268,(R Z5714 u103 103),Z2268,Z2268⟩,⟨(R u57 Z2953 57),Z6622,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,(R Z5319 u90 90),Z1738,Z1738⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5800 u126 126),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R u128 Z3307 128),(R Z6941 u80 80),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4596,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1937,(R Z5430 u93 93),Z1937,Z1937⟩,⟨Z2663,Z5978,Z2663,Z2663⟩,⟨Z3582,(R Z7197 u80 80),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z978 4),(R Z4732 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2115 121),(R Z5565 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2760 53),(R (R Z6306 u80 80) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3829,(R Z7466 u80 80),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R Z7477 u80 80),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z5068 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R (R Z5570 u93 93) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2782 117),(R Z6326 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4254 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1358,(R (R Z5185 u86 86) u126 126),Z1358,Z1358⟩,⟨Z2273,(R Z5722 u103 103),Z2273,Z2273⟩,⟨(R u121 Z2975 121),Z6653,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z436,Z4486,Z436,Z436⟩,⟨Z1750,(R (R Z5330 u90 90) u93 93),Z1750,Z1750⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5805 u126 126),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z716 15),Z4610,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1948,Z5453,Z1948,Z1948⟩,⟨Z2669,Z6002,Z2669,Z2669⟩,⟨Z3591,Z7211,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7571 u88 88),(R u65 Z28 65)⟩,⟨Z1088,(R Z5093 u86 86),Z1088,Z1088⟩,⟨Z2167,(R Z5659 u103 103),Z2167,Z2167⟩,⟨(R u117 Z2845 117),Z6386,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z244,(R (R Z4306 u90 90) u126 126),Z244,Z244⟩,⟨Z1409,Z5221,Z1409,Z1409⟩,⟨Z2294,(R Z5742 u103 103),Z2294,Z2294⟩,⟨(R u121 Z3028 121),Z6757,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z529,(R Z4514 u103 103),Z529,Z529⟩,⟨Z1805,(R (R (R Z5371 u90 90) u103 103) u126 126),Z1805,Z1805⟩,⟨(R u128 Z2492 128),Z5827,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩,⟨⟨Z833,Z4652,Z833,Z833⟩,⟨Z1975,Z5490,Z1975,Z1975⟩,⟨Z2699,Z6086,Z2699,Z2699⟩,⟨Z3670,(R (R Z7295 u80 80) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4133 u86 86) u93 93),(R (R Z7699 u92 92) u95 95),Z88⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5134 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2193,Z5677,Z2193,Z2193⟩,⟨(R u57 Z2920 57),(R Z6471 u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4358,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1568,(R Z5267 u103 103),Z1568,Z1568⟩,⟨Z2359,(R Z5766 u126 126),Z2359,Z2359⟩,⟨(R u128 Z3084 128),Z6869,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4545 u103 103) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1838 4),(R Z5393 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R Z5850 u126 126),Z2582,Z2582⟩,⟨Z3488,(R Z7077 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z894,(R Z4686 u126 126),Z894,Z894⟩,⟨Z2044,(R Z5524 u93 93),Z2044,Z2044⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3727,(R (R Z7402 u80 80) u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4185 u86 86),Z7804,(R u4 Z157 4)⟩,⟨(R u57 Z1244 57),(R Z5160 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2241 u111 111),Z5695,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2942 121),(R Z6577 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4398 u93 93),Z387,Z387⟩,⟨Z1706,Z5297,Z1706,Z1706⟩,⟨(R u47 Z2403 47),(R Z5784 u126 126),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3183 u30 30),Z6912,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z687 78),Z4572,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1893,(R Z5409 u90 90),Z1893,Z1893⟩,⟨Z2634,(R Z5869 u126 126),Z2634,Z2634⟩,⟨Z3540,Z7159,Z3540,Z3540⟩⟩,⟨⟨Z956,Z4718,Z956,Z956⟩,⟨(R Z2078 u103 103),(R Z5544 u93 93),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2748 117),(R Z6258 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3786,(R (R Z7438 u80 80) u92 92),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7506 u88 88),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R Z5073 u86 86) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2138,(R Z5576 u93 93),Z2138,Z2138⟩,⟨(R u53 Z2808 53),(R Z6334 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4270 u90 90) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1365,(R Z5191 u86 86),Z1365,Z1365⟩,⟨Z2278,(R Z5727 u103 103),Z2278,Z2278⟩,⟨(R u57 Z3000 57),Z6666,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4491,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1762,(R (R Z5339 u90 90) u93 93),Z1762,Z1762⟩,⟨(R u47 Z2455 47),Z5810,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3337,(R (R Z6973 u88 88) u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4622,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1954,(R Z5460 u103 103),Z1954,Z1954⟩,⟨Z2678,Z6022,Z2678,Z2678⟩,⟨Z3596,(R (R Z7229 u88 88) u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7616,(R u65 Z32 65)⟩,⟨Z1129,(R Z5101 u86 86),Z1129,Z1129⟩,⟨Z2176,Z5663,Z2176,Z2176⟩,⟨Z2865,(R Z6414 u95 95),Z2865,Z2865⟩⟩,⟨⟨(R Z253 u14 14),(R Z4314 u93 93),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1420 u32 32),(R (R Z5233 u93 93) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2342 u111 111),(R (R Z5748 u103 103) u126 126),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 Z3038 121),(R Z6785 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,(R Z4522 u103 103),Z543,Z543⟩,⟨(R Z1816 u103 103),(R Z5378 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2507,(R Z5835 u126 126),Z2507,Z2507⟩,⟨Z3412,Z7023,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4662,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1984,Z5496,Z1984,Z1984⟩,⟨Z2706,(R Z6110 u80 80),Z2706,Z2706⟩,⟨Z3684,(R Z7305 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4150 u86 86),(R Z7708 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R (R Z5140 u86 86) u103 103),Z1186,Z1186⟩,⟨Z2198,Z5681,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R (R Z6498 u92 92) u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4367,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1572 15),(R Z5275 u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2375,Z5770,Z2375,Z2375⟩,⟨(R u128 Z3095 128),Z6876,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4551 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1854 68),(R Z5397 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,(R Z5855 u126 126),Z2601,Z2601⟩,⟨Z3495,Z7091,Z3495,Z3495⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4696,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2051,(R (R Z5530 u93 93) u126 126),Z2051,Z2051⟩,⟨(R u53 Z2735 53),Z6202,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,(R (R Z7411 u80 80) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4198 u93 93),Z7821,(R u68 Z162 68)⟩,⟨(R u121 Z1277 121),(R Z5165 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z5702,Z2248,Z2248⟩,⟨Z2946,(R Z6585 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4414 u93 93) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1720,Z5309,Z1720,Z1720⟩,⟨(R u47 Z2407 47),(R Z5788 u126 126),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u128 Z3242 128),(R Z6923 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4581 u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u117 Z1914 117),(R Z5414 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,(R Z5895 u80 80),Z2639,Z2639⟩,⟨Z3566,(R Z7179 u95 95),Z3566,Z3566⟩⟩,⟨⟨Z966,Z4725,Z966,Z966⟩,⟨Z2082,(R Z5555 u93 93),Z2082,Z2082⟩,⟨(R u117 Z2752 117),Z6274,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3801,(R (R Z7455 u80 80) u95 95),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7520 u92 92),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R (R Z5079 u86 86) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2151,(R Z5585 u93 93),Z2151,Z2151⟩,⟨(R u53 Z2818 53),(R Z6354 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4282 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5199 u90 90),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2284,(R Z5731 u103 103),Z2284,Z2284⟩,⟨(R u57 Z3010 57),Z6694,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z470,Z4502,Z470,Z470⟩,⟨Z1771,(R Z5356 u90 90),Z1771,Z1771⟩,⟨(R u47 Z2461 47),Z5815,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3353,(R Z6990 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4638,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1964,Z5475,Z1964,Z1964⟩,⟨Z2683,Z6046,Z2683,Z2683⟩,⟨Z3633,(R Z7257 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3907,(R (R Z7654 u88 88) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R (R Z5112 u86 86) u93 93),Z1135,Z1135⟩,⟨Z2183,Z5667,Z2183,Z2183⟩,⟨(R Z2881 u64 64),Z6434,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z4332,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1470 u30 30),Z5250,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u111 111),(R (R Z5752 u103 103) u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3050,(R Z6821 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u4 Z548 4),(R Z4530 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1825 4),(R Z5382 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5841 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,Z7047,Z3418,Z3418⟩⟩,⟨⟨Z875,Z4671,Z875,Z875⟩,⟨(R u47 Z1995 47),(R Z5501 u126 126),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2715,(R Z6134 u95 95),Z2715,Z2715⟩,⟨Z3694,(R (R Z7334 u88 88) u95 95),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4163 u86 86),(R Z7721 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1198,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1198,Z1198⟩,⟨Z2223,Z5686,Z2223,Z2223⟩,⟨(R u121 Z2932 121),(R Z6510 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4380 u93 93) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1672 1),Z5289,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u78 Z2381 78),Z5775,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6892 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z619,Z4560,Z619,Z619⟩,⟨(R u68 Z1862 68),(R (R Z5401 u90 90) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2607,(R Z5860 u126 126),Z2607,Z2607⟩,⟨Z3505,(R Z7120 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z938,(R Z4703 u126 126),Z938,Z938⟩,⟨Z2055,(R (R Z5534 u93 93) u103 103),Z2055,Z2055⟩,⟨(R u117 Z2739 117),Z6217,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3762,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4218,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1310 u30 30),(R Z5171 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2259,(R Z5707 u126 126),Z2259,Z2259⟩,⟨(R u57 Z2950 57),Z6606,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4470 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,(R (R Z5316 u90 90) u103 103),Z1734,Z1734⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5795,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R u128 Z3298 128),(R (R Z6935 u80 80) u92 92),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4588,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1928,(R (R Z5420 u93 93) u103 103),Z1928,Z1928⟩,⟨Z2660,Z5966,Z2660,Z2660⟩,⟨Z3574,(R (R Z7191 u80 80) u92 92),Z3574,Z3574⟩⟩,⟨⟨Z970,(R Z4729 u126 126),Z970,Z970⟩,⟨(R u57 Z2095 57),(R Z5559 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2757 53),(R Z6298 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3826,(R Z7462 u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7553,(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R Z5085 u86 86) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2161,(R Z5655 u103 103),Z2161,Z2161⟩,⟨(R u53 Z2822 53),Z6374,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4294 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1393 u95 95),(R Z5207 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2290,(R (R Z5736 u103 103) u126 126),Z2290,Z2290⟩,⟨(R u57 Z3014 57),Z6740,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,Z4509,Z493,Z493⟩,⟨Z1789,(R (R Z5365 u90 90) u103 103),Z1789,Z1789⟩,⟨Z2469,Z5820,Z2469,Z2469⟩,⟨Z3372,(R Z7005 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4647,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1971,Z5485,Z1971,Z1971⟩,⟨Z2693,Z6074,Z2693,Z2693⟩,⟨Z3642,Z7274,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3966 u126 126),(R Z7667 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1153,(R Z5130 u86 86),Z1153,Z1153⟩,⟨Z2187,Z5671,Z2187,Z2187⟩,⟨(R Z2908 u88 88),(R Z6462 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z310,Z4343,Z310,Z310⟩,⟨Z1564,(R Z5263 u103 103),Z1564,Z1564⟩,⟨Z2351,Z5762,Z2351,Z2351⟩,⟨(R Z3073 u64 64),(R Z6850 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4540 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1833 4),(R (R Z5388 u90 90) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5845 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3470,(R (R Z7071 u80 80) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z885,Z4680,Z885,Z885⟩,⟨Z2033,Z5507,Z2033,Z2033⟩,⟨(R u53 Z2721 53),Z6150,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3712,(R Z7364 u95 95),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4175 u86 86),(R Z7782 u95 95),(R u4 Z153 4)⟩,⟨(R Z1208 u32 32),(R (R Z5155 u86 86) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),(R Z5691 u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6518 u92 92),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4386 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1692 65),Z5293,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2389 78),Z5779,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3179 u64 64),(R Z6905 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4564,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u53 Z1874 53),(R Z5405 u90 90),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2611,Z5865,Z2611,Z2611⟩,⟨Z3531,(R Z7139 u95 95),Z3531,Z3531⟩⟩,⟨⟨Z945,Z4708,Z945,Z945⟩,⟨Z2071,(R (R Z5539 u93 93) u103 103),Z2071,Z2071⟩,⟨(R u117 Z2743 117),(R Z6236 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,(R (R Z7429 u80 80) u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4238,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1346,(R Z5175 u86 86),Z1346,Z1346⟩,⟨Z2269,(R Z5716 u103 103),Z2269,Z2269⟩,⟨(R u57 Z2954 57),Z6630,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4475,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,(R Z5320 u90 90),Z1743,Z1743⟩,⟨(R u47 Z2415 47),Z5801,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6942 u80 80),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4598,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1939,(R Z5443 u103 103),Z1939,Z1939⟩,⟨Z2665,(R Z5982 u88 88),Z2665,Z2665⟩,⟨Z3583,(R Z7198 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5057 u86 86) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2117 121),(R Z5566 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2761 53),(R (R Z6314 u80 80) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3830,(R Z7468 u80 80),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R Z7479 u80 80),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z5070 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R Z5571 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2785 117),(R Z6328 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,(R (R Z4257 u90 90) u93 93),Z175,Z175⟩,⟨Z1359,(R Z5186 u86 86),Z1359,Z1359⟩,⟨Z2274,(R (R Z5723 u103 103) u126 126),Z2274,Z2274⟩,⟨(R u121 Z2980 121),Z6654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z440,Z4487,Z440,Z440⟩,⟨Z1755,(R (R Z5331 u90 90) u93 93),Z1755,Z1755⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5806,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3321,Z6957,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z717 15),(R Z4614 u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1949,(R Z5454 u103 103),Z1949,Z1949⟩,⟨Z2671,Z6006,Z2671,Z2671⟩,⟨Z3593,Z7213,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7576 u88 88),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5094 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2173,(R Z5660 u103 103),Z2173,Z2173⟩,⟨(R u117 Z2847 117),Z6394,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4309 u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1410,(R (R Z5224 u93 93) u103 103),Z1410,Z1410⟩,⟨Z2295,(R (R Z5745 u103 103) u126 126),Z2295,Z2295⟩,⟨(R u121 Z3029 121),Z6773,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z535,(R Z4516 u103 103),Z535,Z535⟩,⟨(R Z1813 u103 103),(R (R Z5372 u90 90) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 Z2494 128),(R Z5830 u126 126),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3380,Z7018,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,Z5491,Z1976,Z1976⟩,⟨Z2701,Z6094,Z2701,Z2701⟩,⟨Z3672,(R (R Z7298 u80 80) u95 95),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4134 u86 86) u93 93),(R (R Z7701 u92 92) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5135 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u47 Z2194 47),(R Z5678 u126 126),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2921 57),(R Z6474 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R Z4362 u126 126),Z334,Z334⟩,⟨(R u15 Z1569 15),Z5269,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2360,Z5767,Z2360,Z2360⟩,⟨Z3086,Z6870,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4546 u103 103) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1848 68),(R Z5394 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z5851,Z2585,Z2585⟩,⟨Z3489,(R Z7078 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4688 u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2045,(R Z5525 u93 93),Z2045,Z2045⟩,⟨(R u53 Z2729 53),Z6182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3729,(R Z7405 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4186 u86 86),Z7806,(R u4 Z158 4)⟩,⟨(R u57 Z1248 57),(R Z5162 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5696 u126 126),Z2242,Z2242⟩,⟨(R u121 Z2943 121),(R Z6578 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R Z5301 u126 126),Z1712,Z1712⟩,⟨(R u47 Z2404 47),Z5785,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6913,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4574,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u117 Z1903 117),(R (R Z5410 u90 90) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z5870,Z2635,Z2635⟩,⟨Z3546,Z7161,Z3546,Z3546⟩⟩,⟨⟨Z958,Z4719,Z958,Z958⟩,⟨(R Z2079 u103 103),(R Z5547 u93 93),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2749 117),(R Z6260 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R (R Z7442 u80 80) u92 92),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7510 u88 88),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5074 u86 86) u90 90) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2140,(R Z5580 u93 93),Z2140,Z2140⟩,⟨(R u53 Z2809 53),(R Z6342 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4272 u90 90) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1367,(R (R Z5192 u86 86) u126 126),Z1367,Z1367⟩,⟨Z2279,(R Z5728 u103 103),Z2279,Z2279⟩,⟨(R u57 Z3001 57),Z6673,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4492,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1763,(R (R Z5352 u90 90) u103 103),Z1763,Z1763⟩,⟨(R u47 Z2456 47),Z5811,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3341,(R Z6976 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4624,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1961,Z5465,Z1961,Z1961⟩,⟨Z2679,Z6030,Z2679,Z2679⟩,⟨Z3613,(R Z7242 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R (R (R Z7634 u88 88) u92 92) u95 95),(R u65 Z33 65)⟩,⟨Z1130,(R (R (R Z5104 u86 86) u93 93) u103 103),Z1130,Z1130⟩,⟨Z2177,Z5664,Z2177,Z2177⟩,⟨Z2875,Z6418,Z2875,Z2875⟩⟩,⟨⟨(R Z254 u14 14),Z4322,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1461,(R Z5234 u93 93),Z1461,Z1461⟩,⟨(R Z2344 u111 111),(R Z5749 u103 103),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 Z3039 121),(R Z6787 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4524 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1817 u103 103),(R Z5379 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5836,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7038 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R Z4666 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u47 Z1985 47),(R Z5497 u126 126),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2707,Z6114,Z2707,Z2707⟩,⟨Z3690,Z7314,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4154 u86 86),(R Z7712 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1189,(R (R Z5141 u86 86) u103 103),Z1189,Z1189⟩,⟨(R u47 Z2207 47),Z5683,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2928 57),(R Z6501 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4373 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u15 Z1573 15),Z5276,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2376,Z5771,Z2376,Z2376⟩,⟨(R Z3102 u92 92),Z6884,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z599,(R Z4552 u103 103),Z599,Z599⟩,⟨(R u68 Z1857 68),(R Z5398 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z5856,Z2602,Z2602⟩,⟨Z3498,(R (R Z7107 u88 88) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4697,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2052,(R Z5531 u93 93),Z2052,Z2052⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3739,(R (R Z7414 u80 80) u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4206,Z7823,(R u68 Z163 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5168 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2254,(R Z5703 u126 126),Z2254,Z2254⟩,⟨(R u57 Z2947 57),(R Z6594 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4418 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,(R Z5310 u126 126),Z1724,Z1724⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5789,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R (R Z3263 u95 95) u111 111),Z6927,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4582 u126 126),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u117 Z1917 117),(R (R Z5415 u90 90) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2645,Z5954,Z2645,Z2645⟩,⟨Z3568,Z7182,Z3568,Z3568⟩⟩,⟨⟨Z967,Z4726,Z967,Z967⟩,⟨Z2083,(R Z5556 u93 93),Z2083,Z2083⟩,⟨(R u53 Z2754 53),Z6278,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3803,(R (R Z7456 u80 80) u95 95),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7535 u95 95),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R (R Z5080 u86 86) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2154,(R (R Z5586 u93 93) u126 126),Z2154,Z2154⟩,⟨(R u53 Z2819 53),(R Z6358 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4286 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5201 u90 90),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2285,(R Z5733 u103 103),Z2285,Z2285⟩,⟨(R u57 Z3011 57),(R Z6716 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4504,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1782,(R (R Z5361 u90 90) u126 126),Z1782,Z1782⟩,⟨(R u47 Z2463 47),(R Z5816 u126 126),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3355,(R Z7001 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4642 u126 126),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1965,(R Z5479 u126 126),Z1965,Z1965⟩,⟨Z2684,(R Z6054 u88 88),Z2684,Z2684⟩,⟨Z3635,(R Z7259 u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3915,(R (R Z7658 u88 88) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R (R Z5114 u86 86) u93 93),Z1137,Z1137⟩,⟨Z2184,Z5668,Z2184,Z2184⟩,⟨(R Z2883 u64 64),Z6442,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,Z4334,Z281,Z281⟩,⟨(R Z1471 u30 30),Z5251,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z5753,Z2348,Z2348⟩,⟨Z3052,(R Z6823 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),(R Z4534 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1827 4),(R Z5383 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5842,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,(R Z7056 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z877,Z4672,Z877,Z877⟩,⟨Z2000,Z5502,Z2000,Z2000⟩,⟨Z2716,Z6138,Z2716,Z2716⟩,⟨Z3696,(R Z7337 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4164 u86 86),(R Z7723 u92 92),(R u4 Z146 4)⟩,⟨(R Z1203 u32 32),(R (R Z5147 u86 86) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z5687,Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R Z6513 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4381 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1674 1),(R Z5290 u126 126),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u78 Z2383 78),Z5776,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6901,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4561,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1863 68),(R Z5402 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2608,Z5861,Z2608,Z2608⟩,⟨Z3506,(R Z7123 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z940,Z4705,Z940,Z940⟩,⟨Z2056,(R (R Z5535 u93 93) u103 103),Z2056,Z2056⟩,⟨(R u117 Z2740 117),Z6218,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R (R (R Z7425 u80 80) u88 88) u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4222,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1311 u30 30),(R Z5172 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2264,(R Z5709 u103 103),Z2264,Z2264⟩,⟨(R u57 Z2951 57),Z6610,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4471 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,(R Z5317 u90 90),Z1735,Z1735⟩,⟨(R u47 Z2412 47),Z5797,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z6937 u80 80) u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4590,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1931,(R Z5424 u93 93),Z1931,Z1931⟩,⟨Z2661,(R Z5970 u80 80),Z2661,Z2661⟩,⟨Z3575,(R (R Z7193 u80 80) u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z973 4),(R Z4730 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2105,(R Z5563 u93 93),Z2105,Z2105⟩,⟨(R u53 Z2758 53),(R (R Z6302 u80 80) u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3827,(R Z7463 u80 80),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7555,(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2163,(R Z5656 u103 103),Z2163,Z2163⟩,⟨(R u117 Z2833 117),Z6377,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4298 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1396,(R Z5208 u93 93),Z1396,Z1396⟩,⟨Z2291,(R Z5737 u103 103),Z2291,Z2291⟩,⟨(R u57 Z3015 57),Z6750,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4510,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1790,(R (R Z5366 u90 90) u103 103),Z1790,Z1790⟩,⟨Z2472,(R Z5821 u126 126),Z2472,Z2472⟩,⟨Z3373,(R Z7007 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z811,Z4648,Z811,Z811⟩,⟨Z1972,(R Z5486 u126 126),Z1972,Z1972⟩,⟨Z2694,Z6077,Z2694,Z2694⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4122 u86 86),(R Z7673 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,(R Z5131 u86 86),Z1155,Z1155⟩,⟨Z2188,Z5673,Z2188,Z2188⟩,⟨(R u57 Z2914 57),(R Z6466 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4346,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u15 Z1565 15),(R Z5264 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2353,Z5763,Z2353,Z2353⟩,⟨(R Z3074 u64 64),Z6858,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4541 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1834 4),(R Z5389 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z5846,Z2560,Z2560⟩,⟨Z3471,(R (R Z7073 u80 80) u95 95),Z3471,Z3471⟩⟩,⟨⟨Z887,Z4682,Z887,Z887⟩,⟨Z2038,(R Z5508 u126 126),Z2038,Z2038⟩,⟨(R u53 Z2722 53),Z6154,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3713,(R Z7365 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4178 u86 86),(R Z7783 u95 95),(R u4 Z154 4)⟩,⟨Z1235,(R Z5156 u86 86),Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z5692,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6526 u92 92),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4390 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u78 Z2392 78),Z5780,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6906 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4566,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u53 Z1879 53),(R (R Z5406 u90 90) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,(R Z5866 u126 126),Z2613,Z2613⟩,⟨Z3533,(R Z7141 u95 95),Z3533,Z3533⟩⟩,⟨⟨Z948,(R Z4713 u126 126),Z948,Z948⟩,⟨Z2072,(R (R (R Z5540 u93 93) u103 103) u126 126),Z2072,Z2072⟩,⟨(R u117 Z2744 117),Z6238,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R (R Z7430 u80 80) u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4242,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1347,(R (R Z5176 u86 86) u126 126),Z1347,Z1347⟩,⟨Z2270,(R Z5717 u103 103),Z2270,Z2270⟩,⟨(R u57 Z2955 57),Z6634,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R (R Z5325 u90 90) u126 126),Z1744,Z1744⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5802,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z6944 u80 80),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4600,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1942,Z5445,Z1942,Z1942⟩,⟨Z2666,(R Z5986 u92 92),Z2666,Z2666⟩,⟨Z3585,(R Z7200 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z982 4),(R Z5064 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R Z5567 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2762 53),(R (R Z6316 u80 80) u95 95),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3833,(R Z7472 u80 80),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7484 u80 80),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z5071 u86 86) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2136,(R Z5574 u93 93),Z2136,Z2136⟩,⟨Z2806,(R Z6330 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4258 u90 90) u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1363,(R Z5189 u86 86),Z1363,Z1363⟩,⟨Z2275,(R Z5724 u103 103),Z2275,Z2275⟩,⟨(R (R Z2998 u90 90) u126 126),Z6657,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z450,Z4488,Z450,Z450⟩,⟨Z1760,(R (R Z5332 u90 90) u93 93),Z1760,Z1760⟩,⟨(R u47 (R u15 Z2421 15) 47),Z5807,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3331,Z6964,Z3331,Z3331⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4618,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1951,(R Z5456 u103 103),Z1951,Z1951⟩,⟨Z2672,Z6010,Z2672,Z2672⟩,⟨Z3594,Z7220,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R Z7586 u92 92),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z5095 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2174,(R (R Z5661 u103 103) u126 126),Z2174,Z2174⟩,⟨(R Z2857 u103 103),(R Z6402 u88 88),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4310 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5228 u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,(R Z5746 u103 103),Z2313,Z2313⟩,⟨(R u121 Z3036 121),(R (R Z6781 u80 80) u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4518 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1814 u103 103),(R Z5374 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 Z2497 128),Z5831,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3382,Z7020,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1978,(R Z5492 u126 126),Z1978,Z1978⟩,⟨Z2703,Z6102,Z2703,Z2703⟩,⟨Z3675,(R Z7301 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4142 u86 86),(R (R Z7703 u92 92) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5136 u86 86) u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u47 Z2195 47),Z5679,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2922 57),(R Z6478 u88 88),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4365,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u15 Z1570 15),Z5270,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2362,Z5768,Z2362,Z2362⟩,⟨(R u128 Z3089 128),Z6872,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4548 u103 103) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1851 68),(R (R Z5395 u90 90) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,(R Z5852 u126 126),Z2598,Z2598⟩,⟨Z3491,(R Z7080 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z913 u86 86),Z4690,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2046,(R Z5526 u93 93),Z2046,Z2046⟩,⟨(R u53 Z2731 53),(R Z6186 u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3730,(R Z7406 u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4187 u86 86),Z7810,(R u68 Z160 68)⟩,⟨(R u57 Z1254 57),(R (R Z5163 u86 86) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2243,Z5698,Z2243,Z2243⟩,⟨(R u121 Z2944 121),(R Z6581 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4410 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1715,Z5302,Z1715,Z1715⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5786 u126 126),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3211,Z6915,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4578,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u117 Z1905 117),(R Z5411 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2636,(R Z5871 u126 126),Z2636,Z2636⟩,⟨Z3550,(R Z7173 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z961,Z4720,Z961,Z961⟩,⟨(R Z2080 u103 103),(R Z5550 u93 93),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2750 117),Z6262,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3794,(R (R Z7453 u80 80) u95 95),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R (R Z7513 u92 92) u95 95),(R u1 Z16 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5076 u86 86) u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2147,(R Z5583 u93 93),Z2147,Z2147⟩,⟨(R u53 Z2810 53),(R Z6344 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4274 u90 90),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1381,(R (R Z5194 u90 90) u93 93),Z1381,Z1381⟩,⟨Z2280,(R Z5729 u103 103),Z2280,Z2280⟩,⟨(R u57 Z3002 57),Z6674,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z464,Z4496,Z464,Z464⟩,⟨Z1764,(R Z5354 u90 90),Z1764,Z1764⟩,⟨(R u47 Z2458 47),Z5813,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3351,(R Z6980 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z722 15),Z4626,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1962,Z5472,Z1962,Z1962⟩,⟨Z2680,Z6034,Z2680,Z2680⟩,⟨Z3620,(R Z7244 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R (R Z7637 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z5106 u86 86) u93 93),Z1132,Z1132⟩,⟨Z2178,Z5665,Z2178,Z2178⟩,⟨Z2878,Z6422,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z263 78),(R Z4326 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1464,(R Z5247 u103 103),Z1464,Z1464⟩,⟨(R Z2345 u111 111),(R (R Z5750 u103 103) u126 126),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 Z3040 121),(R Z6789 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4526 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1818,(R (R Z5380 u90 90) u126 126),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5837 u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R Z7042 u92 92),Z3415,Z3415⟩⟩,⟨⟨Z859,(R Z4667 u126 126),Z859,Z859⟩,⟨(R u47 Z1986 47),Z5498,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2713,(R Z6122 u88 88),Z2713,Z2713⟩,⟨Z3691,Z7315,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4158 u86 86),(R Z7716 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1192,(R (R Z5142 u86 86) u103 103),Z1192,Z1192⟩,⟨Z2217,Z5684,Z2217,Z2217⟩,⟨(R u57 Z2929 57),(R Z6502 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4374 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1659,(R Z5283 u126 126),Z1659,Z1659⟩,⟨(R u78 Z2378 78),(R Z5772 u126 126),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6886 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4554,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1859 68),(R Z5399 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,(R Z5858 u126 126),Z2605,Z2605⟩,⟨Z3500,(R Z7112 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z917,Z4700,Z917,Z917⟩,⟨Z2053,(R (R Z5532 u93 93) u103 103),Z2053,Z2053⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3741,(R Z7416 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4210 u103 103),Z7833,(R u68 Z164 68)⟩,⟨Z1302,(R Z5169 u86 86),Z1302,Z1302⟩,⟨Z2256,Z5704,Z2256,Z2256⟩,⟨(R u57 Z2948 57),(R Z6596 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4419 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1726,Z5311,Z1726,Z1726⟩,⟨(R u47 Z2409 47),Z5792,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u128 Z3295 128),(R Z6932 u80 80),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4586,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1924,(R Z5416 u90 90),Z1924,Z1924⟩,⟨Z2647,Z5958,Z2647,Z2647⟩,⟨Z3570,Z7186,Z3570,Z3570⟩⟩,⟨⟨Z968,Z4727,Z968,Z968⟩,⟨(R u57 Z2086 57),(R (R Z5557 u93 93) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2755 53),Z6286,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3806,(R (R Z7457 u80 80) u95 95),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7537 u95 95),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5081 u86 86) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2157,(R Z5653 u103 103),Z2157,Z2157⟩,⟨(R u53 Z2820 53),(R Z6366 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4287 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1391 u92 92),(R Z5202 u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2287,(R Z5734 u103 103),Z2287,Z2287⟩,⟨(R u57 Z3012 57),(R Z6722 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4505 u126 126),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1787,(R Z5362 u90 90),Z1787,Z1787⟩,⟨Z2465,Z5818,Z2465,Z2465⟩,⟨Z3357,(R Z7003 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),Z4645,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨Z2690,(R Z6058 u92 92),Z2690,Z2690⟩,⟨Z3637,(R Z7263 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3918 u93 93),(R Z7661 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R (R Z5127 u86 86) u103 103),Z1146,Z1146⟩,⟨Z2185,Z5669,Z2185,Z2185⟩,⟨Z2891,(R (R Z6450 u88 88) u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z301 15),Z4338,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1472 u30 30),(R Z5260 u103 103),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2349,(R Z5759 u126 126),Z2349,Z2349⟩,⟨Z3061,(R Z6825 u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z554 4),(R Z4536 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1828 4),(R Z5385 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5843,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩,⟨⟨Z879,Z4676,Z879,Z879⟩,⟨Z2030,Z5505,Z2030,Z2030⟩,⟨Z2717,Z6142,Z2717,Z2717⟩,⟨Z3703,(R Z7341 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4166 u86 86),(R Z7770 u95 95),(R u4 Z147 4)⟩,⟨Z1205,(R Z5149 u86 86),Z1205,Z1205⟩,⟨Z2225,Z5688,Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R Z6514 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4382 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1680,Z5291,Z1680,Z1680⟩,⟨Z2385,(R Z5777 u126 126),Z2385,Z2385⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6902 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4562,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1864 68),(R Z5403 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2609,(R Z5862 u126 126),Z2609,Z2609⟩,⟨Z3527,(R Z7124 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z941,Z4706,Z941,Z941⟩,⟨Z2067,(R (R Z5537 u93 93) u103 103),Z2067,Z2067⟩,⟨(R u117 Z2741 117),Z6226,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R (R Z7426 u80 80) u88 88),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4226,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1313 u30 30),(R Z5173 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2267,(R Z5713 u103 103),Z2267,Z2267⟩,⟨(R u57 Z2952 57),Z6614,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4472 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1737,(R Z5318 u90 90),Z1737,Z1737⟩,⟨(R u47 Z2413 47),Z5799,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6940 u80 80),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4594,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1935,(R (R Z5429 u93 93) u126 126),Z1935,Z1935⟩,⟨Z2662,Z5974,Z2662,Z2662⟩,⟨Z3581,(R Z7196 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z976 4),(R Z4731 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2112 121),(R (R Z5564 u93 93) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2759 53),(R (R Z6304 u80 80) u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3828,(R Z7464 u80 80),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7557,(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5087 u86 86) u90 90),Z1079,Z1079⟩,⟨Z2164,(R Z5657 u103 103),Z2164,Z2164⟩,⟨(R u117 Z2836 117),Z6378,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,(R Z4302 u90 90),Z225,Z225⟩,⟨Z1398,Z5215,Z1398,Z1398⟩,⟨Z2292,(R Z5739 u103 103),Z2292,Z2292⟩,⟨Z3024,(R Z6753 u92 92),Z3024,Z3024⟩⟩,⟨⟨Z517,Z4511,Z517,Z517⟩,⟨Z1791,(R (R Z5369 u90 90) u103 103),Z1791,Z1791⟩,⟨(R Z2480 u64 64),Z5822,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,Z5487,Z1973,Z1973⟩,⟨Z2696,Z6078,Z2696,Z2696⟩,⟨Z3647,Z7279,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4125 u86 86) u90 90),(R Z7674 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R Z5132 u86 86),Z1167,Z1167⟩,⟨Z2189,Z5675,Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R Z6469 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4350,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1566,(R Z5265 u103 103),Z1566,Z1566⟩,⟨Z2354,Z5764,Z2354,Z2354⟩,⟨(R Z3075 u64 64),Z6859,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4542 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1836 4),(R Z5390 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,(R Z5848 u126 126),Z2576,Z2576⟩,⟨Z3475,(R Z7074 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z888,Z4683,Z888,Z888⟩,⟨Z2040,(R (R Z5521 u93 93) u103 103),Z2040,Z2040⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3725,Z7383,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4181 u86 86) u126 126),(R Z7785 u95 95),(R u4 Z155 4)⟩,⟨(R u57 Z1239 57),(R Z5157 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨(R u121 Z2939 121),(R Z6570 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4394 u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1698 65),Z5295,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2395 u126 126),(R Z5781 u126 126),(R Z2395 u126 126),(R Z2395 u126 126)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6908 u95 95),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4568,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1885 53),(R Z5407 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2622,Z5867,Z2622,Z2622⟩,⟨Z3534,(R Z7143 u95 95),Z3534,Z3534⟩⟩,⟨⟨Z950,(R Z4714 u126 126),Z950,Z950⟩,⟨Z2076,(R (R Z5541 u93 93) u103 103),Z2076,Z2076⟩,⟨(R u117 Z2745 117),(R Z6246 u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3782,(R (R Z7432 u80 80) u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4246 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1348,(R Z5177 u86 86),Z1348,Z1348⟩,⟨Z2271,(R Z5718 u103 103),Z2271,Z2271⟩,⟨(R u57 Z2956 57),Z6638,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4480,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,(R Z5326 u90 90),Z1746,Z1746⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5803,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6948 u92 92),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4604,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1945,Z5446,Z1945,Z1945⟩,⟨Z2667,(R Z5994 u95 95),Z2667,Z2667⟩,⟨Z3586,(R Z7204 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z984 4),(R Z5065 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R Z5568 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2763 53),(R Z6318 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3835,(R Z7474 u80 80),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27695 ok27695)
