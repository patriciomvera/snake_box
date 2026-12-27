import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s24470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372080992216517935150) (lf 90117) (lf 90117)) (node (lf 11068532865974057385996) (lf 124807186972732) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 119311441748119) (lf 846777896021753892) (lf 119311441748119) (lf 119311441748119)) (lf 3277079)) (node (node (lf 9597722763) (lf 8486421110491804434490) (lf 9597722763) (lf 9597722763)) (node (lf 1396180759362191382) (lf 846777894411141132) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9003074085041039229092) (lf 140750777417798) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391835)) (node (node (lf 819738705199775878) (lf 9372081014206750490710) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650796011694) (lf 140747018469390) (lf 139650796011694) (lf 139650796011694)) (lf 8523735087) (lf 1135002772535476270)) (node (node (lf 2617548835) (lf 1022424877887946778) (lf 2617548835) (lf 2617548835)) (node (lf 1663115) (lf 7969876227838769135638) (lf 1663115) (lf 1663115)) (lf 16577781943) (lf 1135024762768031830))) (node (node (node (lf 1335443) (lf 9298077846437966217268) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 140752723673156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385241) (lf 140749837746214) (lf 5973385241) (lf 5973385241)) (lf 3424565)) (node (node (lf 96216999387275) (lf 9371927876426256826426) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107974313) (lf 1153029266142167052) (lf 101717107974313) (lf 101717107974313)) (node (lf 7047274569) (lf 1153029269363392572) (lf 7047274569) (lf 7047274569)) (lf 3408231)) (node (node (lf 12416393365) (lf 1022405085738827788) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 101165002620948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811059) (lf 1144013269854748679)) (node (node (lf 56628540203047) (lf 1022408385884373028) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062962225558880396) (lf 855780696558796826) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14020088513050675347548) (lf 1144039658738401380))) (node (node (node (lf 581639) (lf 7527109351664846848054) (lf 581639) (lf 581639)) (node (lf 12148170915) (lf 17181728862) (lf 12148170915) (lf 12148170915)) (node (lf 1126020317460381850) (lf 1044939578966605872) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440961)) (node (node (lf 10805715087) (lf 9298122895628379537484) (lf 10805715087) (lf 10805715087)) (node (lf 105015911276715) (lf 5903651735997144842254) (lf 105015911276715) (lf 105015911276715)) (node (lf 909411) (lf 118760007254104) (lf 909411) (lf 909411)) (lf 3375481)) (node (node (lf 10805797005) (lf 1022405085873045518) (lf 10805797005) (lf 10805797005)) (node (lf 14430052551) (lf 828747003898052630) (lf 14430052551) (lf 14430052551)) (lf 1859763) (lf 981886982274367546)) (node (node (lf 7046766631) (lf 1022424879364341808) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 104463940173850) (lf 5839167571) (lf 5839167571)) (lf 141304358953151) (lf 837765193840148526))) (node (node (node (lf 1646727) (lf 8412679167994082541622) (lf 1646727) (lf 1646727)) (node (lf 103916265447573) (lf 855771899526119436) (lf 103916265447573) (lf 103916265447573)) (node (lf 17181638816) (lf 103366441697340) (lf 17181638816) (lf 17181638816)) (lf 3490125)) (node (node (lf 14161240211) (lf 1026940568519524436) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 828759097989267470) (lf 8389107765) (lf 8389107765)) (node (lf 1126029664382959786) (lf 140751984623704) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3383707)) (node (node (lf 2214813711) (lf 140752723279892) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 1153018271696814102) (lf 7047159881) (lf 7047159881)) (lf 16443547829) (lf 1135019265209892940)) (node (node (lf 385067) (lf 12348842076) (lf 385067) (lf 385067)) (node (lf 48933972254741) (lf 846764697050382368) (lf 48933972254741) (lf 48933972254741)) (lf 3211529) (lf 1035923578652622894)))) (node (node (node (node (lf 548883) (lf 9371765743541136310324) (lf 548883) (lf 548883)) (node (lf 61026049777679) (lf 140752723607612) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 140749837729828) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 13624270987) (lf 1026922976333430842) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 972878683977744396) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029942616135) (lf 118759604584536) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 963870385950048390) (lf 9298194960918998990938) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 21475328032) (lf 855766402504769556) (lf 21475328032) (lf 21475328032)) (lf 17181802728) (lf 837768495663366196)) (node (node (lf 1351717) (lf 1022407286104293408) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 140747555340310) (lf 44535388921869) (lf 44535388921869)) (lf 206716105818216) (lf 1026940570868416602))) (node (node (node (lf 1089541) (lf 1035926877187506228) (lf 1089541) (lf 1089541)) (node (lf 401425) (lf 15234465872) (lf 401425) (lf 401425)) (node (lf 119311374549144) (lf 972878686393663536) (lf 119311374549144) (lf 119311374549144)) (lf 3408183)) (node (node (lf 1187857) (lf 9298194943326812946490) (lf 1187857) (lf 1187857)) (node (lf 101717040857240) (lf 140746884349964) (lf 101717040857240) (lf 101717040857240)) (node (lf 13282128667113555558440) (lf 972880879779774524) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342697)) (node (node (lf 14564139161) (lf 846753702403866636) (lf 14564139161) (lf 14564139161)) (node (lf 125907840344261) (lf 846758099980615700) (lf 125907840344261) (lf 125907840344261)) (lf 2056437) (lf 100064484294710)) (node (node (lf 127005338443943) (lf 1022420480512458788) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729743) (lf 101165405175834) (lf 13624729743) (lf 13624729743)) (lf 114852565098911132447113276) (lf 1144040757645852679))) (node (node (node (lf 1630343) (lf 9297996782744185028662) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 6051198665889813790732) (lf 12550824099) (lf 12550824099)) (node (lf 68725718556749) (lf 882802290296651824) (lf 68725718556749) (lf 68725718556749)) (lf 3178821)) (node (node (lf 11879587985) (lf 9371927886321861476428) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029082) (lf 693632413309550606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811083) (lf 107758448410692) (lf 811083) (lf 811083)) (lf 3473785)) (node (node (lf 12684845197) (lf 1022420479036063758) (lf 12684845197) (lf 12684845197)) (node (lf 127008023044291) (lf 693636812161368086) (lf 127008023044291) (lf 127008023044291)) (lf 1024117) (lf 1135009369605242938)) (node (node (lf 11342766245) (lf 96763667775536) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 84668704325658) (lf 14698602707) (lf 14698602707)) (lf 140204511772862) (lf 8486340039101441851438))) (node (node (node (lf 1646725) (lf 8486484158687564480566) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 828752500785184780) (lf 134702591025301) (lf 134702591025301)) (node (lf 811043) (lf 140750106329148) (lf 811043) (lf 811043)) (lf 3342673)) (node (node (lf 10182836929063844724740) (lf 1035953265466703956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139100906021045) (lf 104465953832974) (lf 139100906021045) (lf 139100906021045)) (lf 893029) (lf 3506559)) (node (node (lf 6375612431) (lf 124806919012374) (lf 6375612431) (lf 6375612431)) (node (lf 14564270277) (lf 101165136838678) (lf 14564270277) (lf 14564270277)) (lf 974935) (lf 1144026463994478599)) (node (node (lf 12550791339) (lf 17181376611) (lf 12550791339) (lf 12550791339)) (node (lf 102762974708232082422267924) (lf 140750240350240) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326217) (lf 8412679163596036030510)))) (node (node (node (node (lf 1335429) (lf 8486340042399976734772) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 16845881438) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068054) (lf 846766896073637924) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391789)) (node (node (lf 9887797105876965343236) (lf 8043744288718243676218) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841239) (lf 855787292689137676) (lf 105015642841239) (lf 105015642841239)) (node (lf 108203214782563297027211302) (lf 127555697705054) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3514795)) (node (node (lf 5972893719) (lf 9371981942711529554020) (lf 5972893719) (lf 5972893719)) (node (lf 5033746499) (lf 828752501322055700) (lf 5033746499) (lf 5033746499)) (lf 17181769904) (lf 981883683739484212)) (node (node (lf 125906229436579) (lf 846764697520144416) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140365) (lf 140747555454998) (lf 51132727140365) (lf 51132727140365)) (lf 1040507) (lf 1135026961791287386))) (node (node (node (lf 565253) (lf 9371909858729212428340) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 124809066020952) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 855787295105056816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391803)) (node (node (lf 5435957263) (lf 981896874993287244) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 5903633721598635327502) (lf 1531963) (lf 1531963)) (node (lf 15638241481) (lf 140750105575484) (lf 15638241481) (lf 15638241481)) (lf 3457387)) (node (node (lf 6107389979) (lf 124803965648908) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 972881983049498644) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056439) (lf 1035927978779656246)) (node (node (lf 127005875298467) (lf 1022413883576811558) (lf 127005875298467) (lf 127005875298467)) (node (lf 1622158) (lf 140749837647898) (lf 1622158) (lf 1622158)) (lf 1153060609606910140) (lf 6862999539014284247086))) (node (node (node (lf 598033) (lf 8412634131997808754742) (lf 598033) (lf 598033)) (node (lf 33538661720085) (lf 828744804203675660) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087639) (lf 140749300170800) (lf 6376087639) (lf 6376087639)) (lf 3162439)) (node (node (lf 5570207763) (lf 9298194953222417596492) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 855771899660337166) (lf 1548349) (lf 1548349)) (node (lf 1941731) (lf 140750642446404) (lf 1941731) (lf 1941731)) (lf 3375485)) (node (node (lf 12684796045) (lf 1022405086275698708) (lf 12684796045) (lf 12684796045)) (node (lf 4899528773) (lf 855771900197208086) (lf 4899528773) (lf 4899528773)) (lf 8389566565) (lf 112159112200268)) (node (node (lf 11879653541) (lf 103366441852988) (lf 11879653541) (lf 11879653541)) (node (lf 14698569875) (lf 828753601639006240) (lf 14698569875) (lf 14698569875)) (lf 2105597) (lf 7896125293534955274286))) (node (node (node (lf 1384601) (lf 9371972910223507357750) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 738667310877016076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1859747) (lf 12752191582) (lf 1859747) (lf 1859747)) (lf 3490133)) (node (node (lf 810731505810817156) (lf 1144040757645852756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911309487) (lf 101164599984142) (lf 105015911309487) (lf 105015911309487)) (lf 1941733) (lf 837765197128482862)) (node (node (lf 6375530511) (lf 124804636835862) (lf 6375530511) (lf 6375530511)) (node (lf 6107537483) (lf 846759199492243478) (lf 6107537483) (lf 6107537483)) (lf 8523800631) (lf 125353251864660)) (node (node (lf 837765199679471754) (lf 882808887701962812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232775721031) (lf 87967104892960) (lf 52232775721031) (lf 52232775721031)) (lf 3260685) (lf 8486484154289517969454)))) (node (node (node (node (lf 1335431) (lf 7896125296833490157620) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 1022435875822960708) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401685) (lf 882795693226885156) (lf 5973401685) (lf 5973401685)) (lf 3408175)) (node (node (lf 918813498284261508) (lf 9371909862027747311674) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 104463000535052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1044962122311188646) (lf 104466221875260) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457381)) (node (node (lf 10268893333) (lf 1022395190134030348) (lf 10268893333) (lf 10268893333)) (node (lf 14161600707) (lf 846777894948012052) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 1135006071070359604)) (node (node (lf 1026919682161262724) (lf 124805307826208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 720660608143589402) (lf 112713566560397) (lf 112713566560397)) (lf 2089211) (lf 1135032458745249797))) (node (node (node (lf 1613957) (lf 9371927873127721943092) (lf 1613957) (lf 1613957)) (node (lf 3691405347) (lf 16845095004) (lf 3691405347) (lf 3691405347)) (node (lf 137453652033738) (lf 104465416454192) (lf 137453652033738) (lf 137453652033738)) (lf 3522875)) (node (node (lf 3288604689) (lf 1144026463994544204) (lf 3288604689) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 675618014800035854) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 893027) (lf 107764890959940) (lf 893027) (lf 893027)) (lf 3391859)) (node (node (lf 14698111115) (lf 1044959917515800588) (lf 14698111115) (lf 14698111115)) (node (lf 12027736542807803314182) (lf 1153040261795479572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2056419) (lf 918836587491065914)) (node (node (lf 8486322021408760414342) (lf 1044959919260631078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 184723389906960) (lf 882809990904578074) (lf 184723389906960) (lf 184723389906960)) (lf 1720444884832141422) (lf 6863008546213539004462))) (node (node (node (lf 1106053) (lf 1026920777310175286) (lf 1106053) (lf 1106053)) (node (lf 93091568025196665124454420) (lf 675616916093714444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2097368) (lf 140749300269104) (lf 2097368) (lf 2097368)) (lf 3293511)) (node (node (lf 10403094675) (lf 1026938369496236116) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 720654012013346830) (lf 4094124085) (lf 4094124085)) (node (lf 1859787) (lf 127550328897616) (lf 1859787) (lf 1859787)) (lf 3473789)) (node (node (lf 103364831690892) (lf 124804502519828) (lf 103364831690892) (lf 103364831690892)) (node (lf 5973286981) (lf 720658410059857942) (lf 5973286981) (lf 5973286981)) (lf 7852564533) (lf 981896877879017548)) (node (node (lf 15637815465) (lf 15235268792) (lf 15637815465) (lf 15637815465)) (node (lf 48933972369429) (lf 101165807829024) (lf 48933972369429) (lf 48933972369429)) (lf 3514795) (lf 9371864819434403758126))) (node (node (node (lf 1138699) (lf 918836584202731578) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 7231916387398939181068) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280612) (lf 972885284000301124) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227993)) (node (node (lf 84023517546404981246148614) (lf 9298140915524447191126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015844192430) (lf 1153024868229808142) (lf 105015844192430) (lf 105015844192430)) (lf 15906676941) (lf 981880385204600878)) (node (node (lf 270361) (lf 124806919045146) (lf 270361) (lf 270361)) (node (lf 14698520779) (lf 104463671722006) (lf 14698520779) (lf 14698520779)) (lf 17114783975) (lf 139647037456468)) (node (node (lf 7315365937) (lf 124807186874428) (lf 7315365937) (lf 7315365937)) (node (lf 103367511432038939215151174) (lf 140748226543648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925) (lf 9298185929530488422446))))) (node (node (node (node (node (lf 155653) (lf 8043600170231632674868) (lf 155653) (lf 155653)) (node (lf 11068532865973654683660) (lf 103360737558588) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 135804250415303) (lf 882806693040783396) (lf 135804250415303) (lf 135804250415303)) (lf 3490079)) (node (node (lf 10403029131) (lf 9298077849736501100602) (lf 10403029131) (lf 10403029131)) (node (lf 105015777091763) (lf 104465953816588) (lf 105015777091763) (lf 105015777091763)) (node (lf 8707908163813707907236) (lf 12348784720) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440987)) (node (node (lf 963853893275631750) (lf 8486529214475047567450) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094042145) (lf 78071634558990) (lf 4094042145) (lf 4094042145)) (lf 17248919785) (lf 1135002771930857479)) (node (node (lf 11208532131) (lf 124804905173018) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 882787996511272982) (lf 14698504387) (lf 14698504387)) (lf 16577650871) (lf 1144031962022789206))) (node (node (node (lf 1597587) (lf 9371864822732938641460) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 124807857963078) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 1153024869840420902) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3473717)) (node (node (lf 11745239183) (lf 8486529196882861523002) (lf 11745239183) (lf 11745239183)) (node (lf 101717107974297) (lf 76972122832908) (lf 101717107974297) (lf 101717107974297)) (node (lf 7047274537) (lf 1153030368875036732) (lf 7047274537) (lf 7047274537)) (lf 3424615)) (node (node (lf 14563877013) (lf 1022413881831981068) (lf 14563877013) (lf 14563877013)) (node (lf 97926681079912863791333380) (lf 140749837598740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 679987) (lf 1144013270459334708)) (node (node (lf 88858040197222780681601030) (lf 1022413883442593828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129756131049612) (lf 1153018271965249562) (lf 129756131049612) (lf 129756131049612)) (lf 14020088513050675347516) (lf 1135033558861054054))) (node (node (node (lf 1171591) (lf 837769591886659638) (lf 1171591) (lf 1171591)) (node (lf 12148170899) (lf 17181925470) (lf 12148170899) (lf 12148170899)) (node (lf 51133398294605) (lf 140750240481328) (lf 51133398294605) (lf 51133398294605)) (lf 3473729)) (node (node (lf 11879456911) (lf 9371909871923351961676) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 828747003361181710) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007727) (lf 12751454300) (lf 1007727) (lf 1007727)) (lf 3408249)) (node (node (lf 12684894363) (lf 1022407284896333838) (lf 12684894363) (lf 12684894363)) (node (lf 15503794375) (lf 855768601662275606) (lf 15503794375) (lf 15503794375)) (lf 1728691) (lf 1026922978548154426)) (node (node (lf 3288670245) (lf 1022425978875985968) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 140750240301082) (lf 6107603027) (lf 6107603027)) (lf 140754603163894) (lf 7896044228741662457902))) (node (node (node (lf 1187973) (lf 9298122883533751631926) (lf 1187973) (lf 1187973)) (node (lf 134702859493557) (lf 7231844329804901122060) (lf 134702859493557) (lf 134702859493557)) (node (lf 827491) (lf 972880885953790012) (lf 827491) (lf 827491)) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 1035947767908483156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024061) (lf 792711605917188110) (lf 1024061) (lf 1024061)) (node (lf 1941613) (lf 127550328914012) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 6375612443) (lf 1022405086409916438) (lf 6375612443) (lf 6375612443)) (node (lf 13490512069) (lf 846777895082229782) (lf 13490512069) (lf 13490512069)) (lf 138554908639412) (lf 1135019264605519879)) (node (node (lf 483371) (lf 15235219548) (lf 483371) (lf 483371)) (node (lf 51132995510293) (lf 1153024869437767712) (lf 51132995510293) (lf 51132995510293)) (lf 3227913) (lf 1135002771931168814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527109350565335220276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842871013457958) (lf 124807724646468) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804116066455) (lf 855787294299750436) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 13624369291) (lf 1035930175722389562) (lf 13624369291) (lf 13624369291)) (node (lf 135802505339063) (lf 101164465750028) (lf 135802505339063) (lf 135802505339063)) (node (lf 57731273252903) (lf 140751985377368) (lf 57731273252903) (lf 57731273252903)) (lf 3244381)) (node (node (lf 1253401) (lf 9371981937213971415130) (lf 1253401) (lf 1253401)) (node (lf 175925887369248) (lf 7969669061156398088212) (lf 175925887369248) (lf 175925887369248)) (lf 140753327947952) (lf 918833288956182580)) (node (node (lf 55528894308389) (lf 1022408385615937568) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688525) (lf 972859989058846742) (lf 51132458688525) (lf 51132458688525)) (lf 206716105818200) (lf 1035947769988956250))) (node (node (node (lf 106501) (lf 1135006070466052148) (lf 106501) (lf 106501)) (node (lf 11879702697) (lf 15234482256) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 101166881669168) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 1140973581) (lf 9371981919621785370682) (lf 1140973581) (lf 1140973581)) (node (lf 833265998702641304) (lf 140746884366348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15638257893) (lf 1153040264479834172) (lf 15638257893) (lf 15638257893)) (lf 3359083)) (node (node (lf 1269787) (lf 1022420478901846028) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 1153024868632461332) (lf 918844288368394372) (lf 918844288368394372)) (lf 2007267) (lf 963870384741597238)) (node (node (lf 127005875314855) (lf 1022424878559035428) (lf 127005875314855) (lf 127005875314855)) (node (lf 1654982) (lf 101165405274138) (lf 1654982) (lf 1654982)) (lf 1153060609606975724) (lf 1144052852743716988))) (node (node (node (lf 204807) (lf 9371783759039157452854) (lf 204807) (lf 204807)) (node (lf 12550824083) (lf 828743704692031500) (lf 12550824083) (lf 12550824083)) (node (lf 1567303803656110156) (lf 1153029268558086192) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3195205)) (node (node (lf 1204243) (lf 8486529206778466173004) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 693632414114856974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811051) (lf 140750642348100) (lf 811051) (lf 811051)) (lf 3539321)) (node (node (lf 10805747853) (lf 1022424877082640398) (lf 10805747853) (lf 10805747853)) (node (lf 15503909063) (lf 693636812295585814) (lf 15503909063) (lf 15503909063)) (lf 958565) (lf 1144016568860000314)) (node (node (lf 11879653543) (lf 124806381682736) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 855774099891585056) (lf 14430134467) (lf 14430134467)) (lf 17249067261) (lf 9297996778346138517550))) (node (node (node (lf 1253521) (lf 9298140897932261146678) (lf 1253521) (lf 1253521)) (node (lf 134702859460773) (lf 6936714439023520940044) (lf 134702859460773) (lf 134702859460773)) (node (lf 1876195) (lf 12752191568) (lf 1876195) (lf 1876195)) (lf 3375445)) (node (node (lf 10182981044251920580612) (lf 1135032458745249876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 101164599869454) (lf 16980091067) (lf 16980091067)) (lf 8389501005) (lf 3539327)) (node (node (lf 1812127759) (lf 846759199962005526) (lf 1812127759) (lf 1812127759)) (node (lf 15638012101) (lf 101165136855062) (lf 15638012101) (lf 15638012101)) (lf 974903) (lf 1144026464598868044)) (node (node (lf 11745452171) (lf 17181728952) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726246480931749908) (lf 882793493264105504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765) (lf 9298122879135705120814)))) (node (node (node (node (lf 1597573) (lf 9297996781644673400884) (lf 1597573) (lf 1597573)) (node (lf 97318524477583) (lf 127558584090728) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270018969750) (lf 1153024869706203172) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3440941)) (node (node (lf 9731940491) (lf 8412679170193105797178) (lf 9731940491) (lf 9731940491)) (node (lf 105015642742935) (lf 846753701934104588) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108608413863) (lf 17181376606) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)) (node (node (lf 2214797333) (lf 9372081021903331885156) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 828759098391920660) (lf 13356277955) (lf 13356277955)) (lf 974965) (lf 1026919680013271092)) (node (node (lf 810740302977712260) (lf 1022420480244023328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132458639373) (lf 828750302701420570) (lf 51132458639373) (lf 51132458639373)) (lf 1007707) (lf 1135026961187028999))) (node (node (node (lf 1155205) (lf 8412697181293080428596) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 1044959922616074328) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 846773493143404592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440955)) (node (node (lf 2214731789) (lf 1026932871938080844) (lf 2214731789) (lf 2214731789)) (node (lf 11585104750433446281258) (lf 828744804337893390) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15638241449) (lf 140750105591868) (lf 15638241449) (lf 15638241449)) (lf 3285391)) (node (node (lf 12550627475) (lf 1022435872064864268) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 104463537504276) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2023651) (lf 1135007170581987382)) (node (node (lf 127005875364007) (lf 846767996055027750) (lf 127005875364007) (lf 127005875364007)) (node (lf 184723389907016) (lf 855787293628661786) (lf 184723389907016) (lf 184723389907016)) (lf 1139548161054703804) (lf 7896017207143898185774))) (node (node (node (lf 335897) (lf 9298077847537477845046) (lf 335897) (lf 335897)) (node (lf 11363464594523139899412) (lf 855766401967898636) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8523604059) (lf 972874282844225584) (lf 8523604059) (lf 8523604059)) (lf 3211591)) (node (node (lf 1812127763) (lf 9371981929517390020684) (lf 1812127763) (lf 1812127763)) (node (lf 4094124085) (lf 7231844330904412749838) (lf 4094124085) (lf 4094124085)) (node (lf 2056429) (lf 140750642462788) (lf 2056429) (lf 2056429)) (lf 3391869)) (node (node (lf 846764701211852940) (lf 124806918995988) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5436416071) (lf 7231844335302459260950) (lf 5436416071) (lf 5436416071)) (lf 8389566549) (lf 112155823800327)) (node (node (lf 12416524453) (lf 124807187726396) (lf 12416524453) (lf 12416524453)) (node (lf 981902380672499858) (lf 828759099197227040) (lf 981902380672499858) (lf 981902380672499858)) (lf 3162371) (lf 8043699246124900122670))) (node (node (node (lf 1646745) (lf 9298194941127789690934) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 1153011673955860492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 127556101013608) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 1237015) (lf 1144052852273938516) (lf 1237015) (lf 1237015)) (node (lf 140200551866551) (lf 1044936278150021134) (lf 140200551866551) (lf 140200551866551)) (lf 2072813) (lf 918829990421299246)) (node (node (lf 1288081172622163982) (lf 1044959918186889238) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 6107521035) (lf 1153024868766679062) (lf 6107521035) (lf 6107521035)) (lf 7986798679) (lf 126452763508820)) (node (node (lf 4094042149) (lf 1022424880169648188) (lf 4094042149) (lf 4094042149)) (node (lf 52232775720983) (lf 140748226428960) (lf 52232775720983) (lf 52232775720983)) (lf 3326221) (lf 9298140893534214635566)))) (node (node (node (node (lf 1204363) (lf 8043699249423435006004) (lf 1204363) (lf 1204363)) (node (lf 855780697969082534) (lf 124807723843652) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5973401673) (lf 8560172045895129923620) (lf 5973401673) (lf 5973401673)) (lf 3457327)) (node (node (lf 1171471) (lf 8412697184591615311930) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 104463000633356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108012517094375590) (lf 140750240579644) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533)) (node (node (lf 10805780631) (lf 1022398488668962828) (lf 10805780631) (lf 10805780631)) (node (lf 14161633475) (lf 104465953882132) (lf 14161633475) (lf 14161633475)) (lf 974931) (lf 1135006070465789959)) (node (node (lf 1026919682362613892) (lf 1022435873407041568) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 130305886822541) (lf 720660608948895770) (lf 130305886822541) (lf 130305886822541)) (lf 2056411) (lf 1135032459349426276))) (node (node (node (lf 122887) (lf 9371972909123995729972) (lf 122887) (lf 122887)) (node (lf 3959840803) (lf 127558583386204) (lf 3959840803) (lf 3959840803)) (node (lf 137453652033690) (lf 972881984928546864) (lf 137453652033690) (lf 137453652033690)) (lf 3350935)) (node (node (lf 5436088337) (lf 8043744298613848326220) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 675618015605342222) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007725) (lf 107764890976324) (lf 1007725) (lf 1007725)) (lf 3424627)) (node (node (lf 14698373275) (lf 140752723214348) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 81370169442324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056403) (lf 918836583665713159)) (node (node (lf 1384489) (lf 124806919225392) (lf 1384489) (lf 1384489)) (node (lf 184723389874192) (lf 104463940059162) (lf 184723389874192) (lf 184723389874192)) (lf 1720444884832141406) (lf 8043600166933097791534))) (node (node (node (lf 1187975) (lf 1135007169977679926) (lf 1187975) (lf 1187975)) (node (lf 11363716799950764670996) (lf 828747003226963980) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1769632) (lf 140749300285488) (lf 1769632) (lf 1769632)) (lf 3342663)) (node (node (lf 10403111059) (lf 1035945568885194836) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 1153009475066789902) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859755) (lf 17180622928) (lf 1859755) (lf 1859755)) (lf 3506557)) (node (node (lf 103364428988556) (lf 1022435872601735188) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047028805) (lf 1153009475603660822) (lf 7047028805) (lf 7047028805)) (lf 7852433461) (lf 1026932874152804428)) (node (node (lf 15637881001) (lf 16845881528) (lf 15637881001) (lf 15637881001)) (node (lf 46734814781461) (lf 101165807927328) (lf 46734814781461) (lf 46734814781461)) (lf 3547567) (lf 963865983540953134))) (node (node (node (lf 1006739467) (lf 7896125300132025040954) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 792710505600253964) (lf 30239992635415) (lf 30239992635415)) (node (lf 107598678076771388835266596) (lf 107764488306756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277145)) (node (node (lf 118207768879251) (lf 9371927891819419615318) (lf 118207768879251) (lf 118207768879251)) (node (lf 1144019321196298414) (lf 104463134851086) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16980484301) (lf 1026916381478387758)) (node (node (lf 270353) (lf 846761398985261082) (lf 270353) (lf 270353)) (node (lf 13758980235) (lf 104463671738390) (lf 13758980235) (lf 13758980235)) (lf 17114783959) (lf 981902375437156438)) (node (node (lf 4093943821) (lf 972880880249536572) (lf 4093943821) (lf 4093943821)) (node (lf 103367511432038939215151126) (lf 828759099465662500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277077) (lf 9371972905825460846638))))) (node (node (node (node (node (lf 548869) (lf 8412535051706494795828) (lf 548869) (lf 548869)) (node (lf 11068532865974057336844) (lf 1044938474623098940) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 119311441649815) (lf 101166076362788) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 10403045515) (lf 9371864826031473524794) (lf 10403045515) (lf 10403045515)) (node (lf 101717107957911) (lf 882806691430170636) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003074083391570215076) (lf 12348801104) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473755)) (node (node (lf 7896026202252887867526) (lf 9298185953719744233562) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175925887369248) (lf 140747018567694) (lf 175925887369248) (lf 175925887369248)) (lf 17248919729) (lf 1144009971790233646)) (node (node (lf 12013838499) (lf 1022435873004388378) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 1153029266813255702) (lf 14698504331) (lf 14698504331)) (lf 7986815065) (lf 1144031961552699399))) (node (node (node (lf 1597603) (lf 981883680853753908) (lf 1597603) (lf 1597603)) (node (lf 401455) (lf 124807858061382) (lf 401455) (lf 401455)) (node (lf 14564384969) (lf 846777896827060272) (lf 14564384969) (lf 14564384969)) (lf 3522869)) (node (node (lf 11745222795) (lf 9298185936127558189114) (lf 11745222795) (lf 11745222795)) (node (lf 833265998702641304) (lf 140746884251660) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7047258185) (lf 103360267681852) (lf 7047258185) (lf 7047258185)) (lf 3457383)) (node (node (lf 12416458905) (lf 101164465807372) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115941660810297348) (lf 7231970434992514236436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 111830139851395718072385586) (lf 837769595174993974)) (node (node (lf 88859811084653856798556166) (lf 124806919127076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 846777895350665242) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 14020088513050675216444) (lf 1144040757645852677))) (node (node (node (lf 1237127) (lf 8412553067204515938358) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 140753059471464) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605909) (lf 882802289357127728) (lf 68725718605909) (lf 68725718605909)) (lf 3522881)) (node (node (lf 10805715085) (lf 8486484170782192386124) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 855768601125404686) (lf 105015911211163) (lf 105015911211163)) (node (lf 909387) (lf 17181425756) (lf 909387) (lf 909387)) (lf 3424633)) (node (node (lf 10403094669) (lf 1022413881966198798) (lf 10403094669) (lf 10403094669)) (node (lf 14430036163) (lf 7231817313704694988822) (lf 14430036163) (lf 14430036163)) (lf 9224480056518695862450) (lf 1035930177802911802)) (node (node (lf 7046766629) (lf 124806381568048) (lf 7046766629) (lf 7046766629)) (node (lf 6107619411) (lf 882790195534528538) (lf 6107619411) (lf 6107619411)) (lf 1153061709118619838) (lf 8043618181331607306286))) (node (node (node (lf 1253509) (lf 9371909859828724056118) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 720652911562194956) (lf 101716973625493) (lf 101716973625493)) (node (lf 843875) (lf 103366441795644) (lf 843875) (lf 843875)) (lf 3244369)) (node (node (lf 1220629) (lf 1135026961187029076) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1153018271159943182) (lf 8389107765) (lf 8389107765)) (node (lf 8389501029) (lf 17180639324) (lf 8389501029) (lf 8389501029)) (lf 3441023)) (node (node (lf 2214780943) (lf 1022408384944848918) (lf 2214780943) (lf 2214780943)) (node (lf 14564270279) (lf 104465953898518) (lf 14564270279) (lf 14564270279)) (lf 1040503) (lf 1144026463994478597)) (node (node (lf 3959808043) (lf 12349038684) (lf 3959808043) (lf 3959808043)) (node (lf 102762974726248130400632900) (lf 104464342810656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260681) (lf 1144009971320127534)))) (node (node (node (node (lf 1138821) (lf 837768492375031860) (lf 1138821) (lf 1138821)) (node (lf 11142328842871013457934) (lf 15235268688) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1108004270019068102) (lf 7231970443788607258660) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326247)) (node (node (lf 7453250302387237781643) (lf 1135009369000935482) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107859607) (lf 101164465766412) (lf 101717107859607) (lf 101717107859607)) (node (lf 108203214782563847118798918) (lf 12348801116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342685)) (node (node (lf 1677910037) (lf 9372081016405773746266) (lf 1677910037) (lf 1677910037)) (node (lf 21475229728) (lf 675621314140225556) (lf 21475229728) (lf 21475229728)) (lf 15839592624) (lf 98964972666932)) (node (node (lf 6778429477) (lf 1022413883174158368) (lf 6778429477) (lf 6778429477)) (node (lf 51132727140421) (lf 82469681070102) (lf 51132727140421) (lf 51132727140421)) (lf 206715971502168) (lf 1035947767908483079))) (node (node (node (lf 172037) (lf 1144013269855010868) (lf 172037) (lf 172037)) (node (lf 11879702673) (lf 127558583386192) (lf 11879702673) (lf 11879702673)) (node (lf 52233044189211) (lf 101166881685552) (lf 52233044189211) (lf 52233044189211)) (lf 3473719)) (node (node (lf 2214731791) (lf 9372080998813587701818) (lf 2214731791) (lf 2214731791)) (node (lf 101717040758936) (lf 828743704826249230) (lf 101717040758936) (lf 101717040758936)) (node (lf 15638257865) (lf 103360401997884) (lf 15638257865) (lf 15638257865)) (lf 3391851)) (node (node (lf 3959644179) (lf 1022424876948422668) (lf 3959644179) (lf 3959644179)) (node (lf 8412634141899923931268) (lf 882809990501924884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007251) (lf 981884783251111990)) (node (node (lf 100617059360931) (lf 124805576359972) (lf 100617059360931) (lf 100617059360931)) (node (lf 13557612686) (lf 101165405290522) (lf 13557612686) (lf 13557612686)) (lf 9445872513900345131196) (lf 1144052852273938439))) (node (node (node (lf 204805) (lf 918834385179476022) (lf 204805) (lf 204805)) (node (lf 1482805) (lf 6936642381429482881036) (lf 1482805) (lf 1482805)) (node (lf 1567320846287716428) (lf 1153030368069730352) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3227973)) (node (node (lf 1543675923) (lf 9298185946023162839116) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 693632414249074702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614443) (lf 1153040265016705092) (lf 614443) (lf 614443)) (lf 3187075)) (node (node (lf 12684894357) (lf 124804099866638) (lf 12684894357) (lf 12684894357)) (node (lf 8486466154191170060422) (lf 1153006177068728342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958549) (lf 1144016568994218042)) (node (node (lf 12416524455) (lf 1044959919931719728) (lf 12416524455) (lf 12416524455)) (node (lf 14430134419) (lf 7231862355198526914592) (lf 14430134419) (lf 14430134419)) (lf 17249067261) (lf 9371783754641110941742))) (node (node (node (lf 1384593) (lf 9371927874227233570870) (lf 1384593) (lf 1384593)) (node (lf 6936804533563976614036) (lf 855774098549407756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892579) (lf 118760007991384) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 12147925139) (lf 1144039658134208596) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 972878684111962126) (lf 16980091061) (lf 16980091061)) (lf 1024109) (lf 810743599364210734)) (node (node (lf 6375563287) (lf 1022424877619511318) (lf 6375563287) (lf 6375563287)) (node (lf 15638143177) (lf 140749837615126) (lf 15638143177) (lf 15638143177)) (lf 8523800679) (lf 117656670355540)) (node (node (lf 12550758563) (lf 17181376635) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 882793494069411872) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 9371909855430677545006)))) (node (node (node (node (lf 1138823) (lf 9371783757939645825076) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 1022425980218163268) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108003719927611542) (lf 104464611147812) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 13758472331) (lf 8486466146488078221370) (lf 13758472331) (lf 13758472331)) (node (lf 7010591510958326464662) (lf 1153024868095590412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108013067185963206) (lf 140753059119208) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3391845)) (node (node (lf 5972893717) (lf 9372081023002843512934) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 855780696156143636) (lf 13624713411) (lf 13624713411)) (lf 958547) (lf 1035926879268028468)) (node (node (lf 1026913085091496068) (lf 124807321747488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 855771900465643546) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1007675) (lf 1135026961925505114))) (node (node (node (lf 1220741) (lf 8486484157588052852788) (lf 1220741) (lf 1220741)) (node (lf 3959857203) (lf 140752723837016) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 1153024870511509552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473723)) (node (node (lf 3288473613) (lf 1035940071327039564) (lf 3288473613) (lf 3288473613)) (node (lf 11585104750433446281242) (lf 855766402102116366) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1049465172316979368) (lf 1153049060572987452) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023)) (node (node (lf 14698111123) (lf 124803965747212) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 104463537520660) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 1144014369836744758)) (node (node (lf 6715398561535624495238) (lf 1022424878693253158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513254010118275088) (lf 846761398515499034) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2089087) (lf 9297969756748374245422))) (node (node (node (lf 598041) (lf 9371864823832450269238) (lf 598041) (lf 598041)) (node (lf 11363716799950764785700) (lf 7231799293808627335180) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8523604055) (lf 1153040263674527792) (lf 8523604055) (lf 8523604055)) (lf 3227975)) (node (node (lf 3422773267) (lf 9372081008709192351820) (lf 3422773267) (lf 3422773267)) (node (lf 499771) (lf 720654011073822734) (lf 499771) (lf 499771)) (node (lf 1941707) (lf 108857960136774) (lf 1941707) (lf 1941707)) (lf 3416479)) (node (node (lf 87971266199692) (lf 846758100450377748) (lf 87971266199692) (lf 87971266199692)) (node (lf 7047028807) (lf 720658409120333846) (lf 7047028807) (lf 7047028807)) (lf 8389566517) (lf 963882479369502796)) (node (node (lf 15637749925) (lf 138001327259708) (lf 15637749925) (lf 15637749925)) (node (lf 51133264076883) (lf 1153018272367902752) (lf 51133264076883) (lf 51133264076883)) (lf 3195139) (lf 8412634127599762243630))) (node (node (node (lf 1646761) (lf 9371981917422762115126) (lf 1646761) (lf 1646761)) (node (lf 9002857884217955877012) (lf 828759097855049740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731139018789) (lf 17181425848) (lf 57731139018789) (lf 57731139018789)) (lf 3424599)) (node (node (lf 3691175955) (lf 8412697199984778100822) (lf 3691175955) (lf 3691175955)) (node (lf 140200551866543) (lf 140749837549582) (lf 140200551866543) (lf 140200551866543)) (lf 1941709) (lf 95666437783598)) (node (node (lf 1288081172219478030) (lf 1022405086678351898) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1679563) (lf 104463671623702) (lf 1679563) (lf 1679563)) (lf 7986798647) (lf 138547391594580)) (node (node (lf 3288637453) (lf 891816086956720188) (lf 3288637453) (lf 3288637453)) (node (lf 48934106488855) (lf 87967239208992) (lf 48934106488855) (lf 48934106488855)) (lf 3211535) (lf 9371927869829187059758)))) (node (node (node (node (lf 1335435) (lf 8412634130898297126964) (lf 1335435) (lf 1335435)) (node (lf 792729753094504590) (lf 124807723860036) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5973401625) (lf 90166262464548) (lf 5973401625) (lf 5973401625)) (lf 3375413)) (node (node (lf 3154255887) (lf 8486484160886587736122) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 104463000649740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1908841) (lf 7969876248729490063420) (lf 1908841) (lf 1908841)) (lf 3539301)) (node (node (lf 12416393367) (lf 1022399588180606988) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 882806691967041556) (lf 1613893) (lf 1613893)) (lf 974899) (lf 1144013269854748677)) (node (node (lf 1368103) (lf 124805307924512) (lf 1368103) (lf 1368103)) (node (lf 129756131049668) (lf 720660609083113498) (lf 129756131049668) (lf 129756131049668)) (lf 2056379) (lf 1135032458745249799))) (node (node (node (lf 188423) (lf 9298194940028278063156) (lf 188423) (lf 188423)) (node (lf 12282405043) (lf 17181728860) (lf 12282405043) (lf 12282405043)) (node (lf 137453651968154) (lf 104465416552496) (lf 137453651968154) (lf 137453651968154)) (lf 3375425)) (node (node (lf 5436219409) (lf 8412679180088710447180) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559979) (lf 675618015739559950) (lf 105016045559979) (lf 105016045559979)) (node (lf 893003) (lf 12751454288) (lf 893003) (lf 893003)) (lf 3539315)) (node (node (lf 981886983751221386) (lf 1022398488803180558) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736550504451858438) (lf 140747421220884) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 2056371) (lf 102263507550266)) (node (node (lf 2751782949) (lf 846773493613166640) (lf 2751782949) (lf 2751782949)) (node (lf 1513254010118275088) (lf 972881983452151834) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1720444884832075870) (lf 9297978763947629002798))) (node (node (node (lf 1253511) (lf 1144014369366638646) (lf 1253511) (lf 1253511)) (node (lf 101716973740197) (lf 693631314603229196) (lf 101716973740197) (lf 101716973740197)) (node (lf 17181638816) (lf 104466222612540) (lf 17181638816) (lf 17181638816)) (lf 3375437)) (node (node (lf 12013723795) (lf 1135024762163740756) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 828752500919402510) (lf 8389107771) (lf 8389107771)) (node (lf 2056363) (lf 17180639312) (lf 2056363) (lf 2056363)) (lf 3539325)) (node (node (lf 103364831641740) (lf 124804502618132) (lf 103364831641740) (lf 103364831641740)) (node (lf 5973352521) (lf 828753600967917590) (lf 5973352521) (lf 5973352521)) (lf 16980549861) (lf 1035940073407561804)) (node (node (lf 8560118009301034123428) (lf 124807724597316) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51133264076869) (lf 101165807943712) (lf 51133264076869) (lf 51133264076869)) (lf 3383707) (lf 981880382318870574))) (node (node (node (lf 1812045835) (lf 8043699252721969889338) (lf 1812045835) (lf 1812045835)) (node (lf 1396180759362289702) (lf 792710506405560332) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 128108474179749) (lf 107764488323140) (lf 128108474179749) (lf 128108474179749)) (lf 3342681)) (node (node (lf 118209782161559) (lf 9298185951520720978006) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650796044470) (lf 104463134867470) (lf 139650796044470) (lf 139650796044470)) (lf 8523735143) (lf 1035923580733145134)) (node (node (lf 1319065) (lf 1022420479841370138) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 140750240268310) (lf 1663171) (lf 1663171)) (lf 17114783927) (lf 981902372551442439)) (node (node (lf 11068316686594471133196) (lf 1022435875286089788) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 103367511432038389123694614) (lf 855780697229885476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326229) (lf 9298194936729743179822))))) (node (node (node (node (node (lf 548875) (lf 9297978767246163886132) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 1044959920737026108) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 101166076379172) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 11476787339) (lf 981886979388637242) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 101164465651724) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 17181376592) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 963870386017198214) (lf 9371972930014716657754) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 21475328048) (lf 140747018584078) (lf 21475328048) (lf 21475328048)) (lf 17248886961) (lf 819754097153851444)) (node (node (lf 8338730055520019054755) (lf 124804905271322) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 82469546754070) (lf 1679437) (lf 1679437)) (lf 1693418338862825560) (lf 1026940570734198874))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798547508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401449) (lf 124809065988176) (lf 401449) (lf 401449)) (node (lf 14564384921) (lf 104465954111536) (lf 14564384921) (lf 14564384921)) (lf 3359031)) (node (node (lf 783705509597364358) (lf 9371972912422530613306) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717040857256) (lf 76972122931212) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047258153) (lf 140750105477180) (lf 7047258153) (lf 7047258153)) (lf 3260777)) (node (node (lf 14563942553) (lf 124806918930444) (lf 14563942553) (lf 14563942553)) (node (lf 125907840311491) (lf 7969840197942238478356) (lf 125907840311491) (lf 125907840311491)) (lf 2023669) (lf 918834388467810358)) (node (node (lf 88859811120682653817520134) (lf 846766896543399972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756131000460) (lf 104465953931290) (lf 129756131000460) (lf 129756131000460)) (lf 14020088513050138345532) (lf 1144040758115811430))) (node (node (node (lf 1368199) (lf 8486340043499488362550) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 828740406157099020) (lf 12282388643) (lf 12282388643)) (node (lf 68725718605901) (lf 882802290162434096) (lf 68725718605901) (lf 68725718605901)) (lf 3547567)) (node (node (lf 11879456909) (lf 9298140910026889052236) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150620029098) (lf 7231817309306648477710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909355) (lf 17181425758) (lf 909355) (lf 909355)) (lf 3449251)) (node (node (lf 12684845205) (lf 846754801915494414) (lf 12684845205) (lf 12684845205)) (node (lf 15503777987) (lf 693636811356061718) (lf 15503777987) (lf 15503777987)) (lf 2007157) (lf 1035930177937129530)) (node (node (lf 7046832169) (lf 1022435874480783408) (lf 7046832169) (lf 7046832169)) (node (lf 5839151123) (lf 84668570009626) (lf 5839151123) (lf 5839151123)) (lf 140754603163838) (lf 8412553062806469427246))) (node (node (node (lf 1384581) (lf 8412697182392592056374) (lf 1384581) (lf 1384581)) (node (lf 134702591025317) (lf 720652912367501324) (lf 134702591025317) (lf 134702591025317)) (node (lf 811075) (lf 103366441812028) (lf 811075) (lf 811075)) (lf 3260753)) (node (node (lf 46732801155093) (lf 1144034160575987796) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 846777894545358862) (lf 12685107381) (lf 12685107381)) (lf 7315693645) (lf 3473791)) (node (node (lf 6375612439) (lf 1022413882503069718) (lf 6375612439) (lf 6375612439)) (node (lf 15638012103) (lf 101165136740374) (lf 15638012103) (lf 15638012103)) (lf 974951) (lf 1144026464464650316)) (node (node (lf 11745452195) (lf 127558584041576) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726248130400632852) (lf 104464342827040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293449) (lf 8043744282121173909550)))) (node (node (node (node (lf 1204357) (lf 8043618184630142189620) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 15235268700) (lf 97318524510351) (lf 97318524510351)) (node (lf 972895731106496662) (lf 846766895268331556) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375405)) (node (node (lf 1155085) (lf 1144016568389894202) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 140749837533196) (lf 135802102669463) (lf 135802102669463)) (node (lf 108203214782563847118798886) (lf 17181376604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 2214797335) (lf 9298194966416557129828) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 855768601528057876) (lf 4765294659) (lf 4765294659)) (lf 17181802672) (lf 963869285229969460)) (node (node (lf 88255274414891845003001860) (lf 124806919094304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 140747555438614) (lf 44535388872717) (lf 44535388872717)) (lf 1024123) (lf 1135026961187028997))) (node (node (node (lf 303109) (lf 8043744285419708792884) (lf 303109) (lf 303109)) (node (lf 97318457376912) (lf 17181728848) (lf 97318457376912) (lf 97318457376912)) (node (lf 104576584825608357357961290) (lf 140749837828144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359035)) (node (node (lf 3288473615) (lf 963882476215369804) (lf 3288473615) (lf 3288473615)) (node (lf 101716906541208) (lf 5682272792713718054926) (lf 101716906541208) (lf 101716906541208)) (node (lf 15638257833) (lf 1044938474623041596) (lf 15638257833) (lf 15638257833)) (lf 3441003)) (node (node (lf 3959644171) (lf 1022425976460066828) (lf 3959644171) (lf 3959644171)) (node (lf 1026930679425286276) (lf 104463537405972) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007219) (lf 1026920779524898870)) (node (node (lf 127005338427555) (lf 1044959919126413348) (lf 127005338427555) (lf 127005338427555)) (node (lf 1654926) (lf 1044936278955327514) (lf 1654926) (lf 1654926)) (lf 1153060609606975676) (lf 1144052852877934716))) (node (node (node (lf 204817) (lf 7896125297933001785398) (lf 204817) (lf 204817)) (node (lf 29140480991253) (lf 666609716973174796) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451415) (lf 96763197915184) (lf 69825364451415) (lf 69825364451415)) (lf 3342661)) (node (node (lf 1812111379) (lf 9371972922318135263308) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 828750301896114190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 109412288176133264657432618) (lf 107758448508996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3219847)) (node (node (lf 12684894349) (lf 124804099964942) (lf 12684894349) (lf 12684894349)) (node (lf 1646665) (lf 828750302432985110) (lf 1646665) (lf 1646665)) (lf 958517) (lf 112155823800325)) (node (node (lf 15637749927) (lf 140754334122032) (lf 15637749927) (lf 15637749927)) (node (lf 14698569923) (lf 738678305993293856) (lf 14698569923) (lf 14698569923)) (lf 2105599) (lf 918829987132964910))) (node (node (node (lf 1646737) (lf 9298185933928534933558) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759972) (lf 7231862344203410636812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859779) (lf 12752191580) (lf 1859779) (lf 1859779)) (lf 3424597)) (node (node (lf 12147957909) (lf 1135033558256894036) (lf 12147957909) (lf 12147957909)) (node (lf 138551150198964) (lf 101164599967758) (lf 138551150198964) (lf 138551150198964)) (lf 893005) (lf 819750798618968110)) (node (node (lf 6375563279) (lf 124804636737558) (lf 6375563279) (lf 6375563279)) (node (lf 1663051) (lf 855787293360226326) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 119855693643860)) (node (node (lf 12550758539) (lf 104466221916220) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587159) (lf 1153029267484344352) (lf 48934106587159) (lf 48934106587159)) (lf 3244301) (lf 8412697177994545545262)))) (node (node (node (node (lf 1204359) (lf 918833285667848244) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 124807723745348) (lf 105015105904783) (lf 105015105904783)) (node (lf 1777753) (lf 104464611246116) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 13758505101) (lf 9298122885732774887482) (lf 13758505101) (lf 13758505101)) (node (lf 9076653869361651925158) (lf 882809989965053964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108013067185963174) (lf 104466221858876) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424613)) (node (node (lf 5972959257) (lf 138001326563388) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 1153018271562596372) (lf 14161584323) (lf 14161584323)) (lf 958515) (lf 1135006070465789957)) (node (node (lf 8412526037914533249156) (lf 1022424878290599968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 7231844337501482516506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2072827) (lf 1144034161046044762))) (node (node (node (lf 1351813) (lf 9298140896832749518900) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 15234482268) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825607806998102042) (lf 882809992380973104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506491)) (node (node (lf 5435957261) (lf 1135019264605585484) (lf 5435957261) (lf 5435957261)) (node (lf 11585104750433446215706) (lf 7231799294908138962958) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 909421) (lf 972885284402954308) (lf 909421) (lf 909421)) (lf 3359091)) (node (node (lf 12550627467) (lf 124803965763596) (lf 12550627467) (lf 12550627467)) (node (lf 12027664485213765386246) (lf 882786897133862932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 2023603) (lf 918836583665713157)) (node (node (lf 8486285992611741450374) (lf 1022425978204897318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513254010118275088) (lf 1153024869035114522) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 14093884496544902529118) (lf 9371756733043346669614))) (node (node (node (lf 79791760605869320014184452) (lf 981884780365381686) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716799950764785684) (lf 675616915288408076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 17248755873) (lf 96763332231216) (lf 17248755873) (lf 17248755873)) (lf 3260743)) (node (node (lf 10134659219) (lf 981902372551442516) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 720654011879129102) (lf 8389107771) (lf 8389107771)) (node (lf 1941675) (lf 6308986960) (lf 1941675) (lf 1941675)) (lf 3441021)) (node (node (lf 103364831690900) (lf 1022424877485293588) (lf 103364831690900) (lf 103364831690900)) (node (lf 5436416069) (lf 720658409925640214) (lf 5436416069) (lf 5436416069)) (lf 7852564565) (lf 963882479503720524)) (node (node (lf 12416589993) (lf 12752191587) (lf 12416589993) (lf 12416589993)) (node (lf 48933972369477) (lf 104465953980448) (lf 48933972369477) (lf 48933972369477)) (lf 3416479) (lf 9298077843139431333934))) (node (node (node (lf 7379454317793767374980) (lf 9372080996614564446262) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857885867424645268) (lf 855780695619272716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 107598678076773038304280644) (lf 107764488208452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841)) (node (node (lf 5838921751) (lf 8486484176279750525014) (lf 5838921751) (lf 5838921751)) (node (lf 140200551833775) (lf 846754801445732366) (lf 140200551833775) (lf 140200551833775)) (lf 16980484325) (lf 963865986695086126)) (node (node (lf 1318945) (lf 1022413882771505178) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 972881983183716374) (lf 13758980291) (lf 13758980291)) (lf 7986667575) (lf 139646903238740)) (node (node (lf 4094042125) (lf 103360737443900) (lf 4094042125) (lf 4094042125)) (node (lf 52232641372183) (lf 140748226527264) (lf 52232641372183) (lf 52232641372183)) (lf 3195157) (lf 8486529190285791756334)))) (node (node (node (node (lf 1597579) (lf 8486421107193269551156) (lf 1597579) (lf 1597579)) (node (lf 855780697969082510) (lf 1044959921273897028) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5973385289) (lf 792724800056721446) (lf 5973385289) (lf 5973385289)) (lf 3391797)) (node (node (lf 9961448974183116652550) (lf 9298140900131284402234) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653868811560468630) (lf 882782499087351820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274597) (lf 882808887232200764) (lf 7047274597) (lf 7047274597)) (lf 3359079)) (node (node (lf 14563877015) (lf 1022401787203895308) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 972878684514615316) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 1144013270325116980)) (node (node (lf 56628003266595) (lf 1044959918857977888) (lf 56628003266595) (lf 56628003266595)) (node (lf 112713499443340) (lf 828759098794573850) (lf 112713499443340) (lf 112713499443340)) (lf 2072701) (lf 1144039658604183652))) (node (node (node (lf 319495) (lf 9372080995515052818484) (lf 319495) (lf 319495)) (node (lf 12550840499) (lf 127558583386206) (lf 12550840499) (lf 12550840499)) (node (lf 1126020317460381850) (lf 104465416568880) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193)) (node (node (lf 9731956877) (lf 8486466156383682871372) (lf 9731956877) (lf 9731956877)) (node (lf 105016045559963) (lf 1153003977508569102) (lf 105016045559963) (lf 105016045559963)) (node (lf 892971) (lf 118760007237720) (lf 892971) (lf 892971)) (lf 3252619)) (node (node (lf 10805797013) (lf 1022399588314824718) (lf 10805797013) (lf 10805797013)) (node (lf 13490512067) (lf 5903651740395191353366) (lf 13490512067) (lf 13490512067)) (lf 1859795) (lf 963872583764852794)) (node (node (lf 3288670247) (lf 1022420481317765168) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 104463940157466) (lf 1728595) (lf 1728595)) (lf 14093884496544902529118) (lf 7527109347266800336942))) (node (node (node (lf 1384583) (lf 8043744286519220420662) (lf 1384583) (lf 1384583)) (node (lf 101716973740181) (lf 828750301761896460) (lf 101716973740181) (lf 101716973740181)) (node (lf 2097312) (lf 882808893406216252) (lf 2097312) (lf 2097312)) (lf 3457357)) (node (node (lf 14161207443) (lf 1144031961552699476) (lf 14161207443) (lf 14161207443)) (node (lf 499765) (lf 828753600431046670) (lf 499765) (lf 499765)) (node (lf 1663147) (lf 118753564786776) (lf 1663147) (lf 1663147)) (lf 3359103)) (node (node (lf 2214813719) (lf 1044959918052671508) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 828759098526138390) (lf 7047094345) (lf 7047094345)) (lf 16980549813) (lf 1135019264605519877)) (node (node (lf 1400875) (lf 15235219536) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 140749837697056) (lf 51133264076821) (lf 51133264076821)) (lf 3178761) (lf 1026916379263664174))) (node (node (node (lf 1812062219) (lf 8412634134196832010298) (lf 1812062219) (lf 1812062219)) (node (lf 1396180759362289686) (lf 1153018271025725452) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9003074085041039229124) (lf 140750643200068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359067)) (node (node (lf 118209782145171) (lf 9371972927815693402198) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796044462) (lf 1153029266276384782) (lf 139650796044462) (lf 139650796044462)) (lf 7449927727) (lf 1135002771930857477)) (node (node (lf 1319057) (lf 138001461231642) (lf 1319057) (lf 1319057)) (node (lf 1794251) (lf 882787995705966614) (lf 1794251) (lf 1794251)) (lf 16577781975) (lf 1026938371710943318)) (node (node (lf 11068532865974057386020) (lf 103360737542204) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 119311441748167) (lf 1153018272636338212) (lf 119311441748167) (lf 119311441748167)) (lf 3211543) (lf 9371981913024715604014))))))
set_option maxRecDepth 524288 in
private def p24470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb2195c03906550cc601c8330865f00e4197433380720cca163c59d058d0b262ce82c88597167416542cd8b3a0b32682c58f1a09120e2358482890b11ac24245b38b2e16ca2d8c5970b6116b62cb85ac8b57165c2d54e118b1e384200cc0370031368e2cd8da29acb011c6b24a7383ee07cc53945d38ba6002a044c0a7010e02242704e1f80ae03a42fb85e09c3b0d3423783190a8902362a280e30119386e26d81ef03da151470cc3cb079a009a046c4db09b202346ae4e1782ba055c04180989c2b13f4247421f83d20bc410f4e1389d206340ff4e118b2616444864e0f8092103a5e7c50109fa1ff25cbcbed08ea2f3a5a9c375075d006602f8019032d0a7e0228047053d2b4e5698b5302d62e5a706cb9b16ae05ac56b4df38c72191c6f94e0b99e21a4a704c46509fe15d470446df8aa2079436f4e098342123a36fc5010c5f163c36f45dd8bba18ba703c55109ca168e2c785a29c0b1274111850a9c07111c4d646158d6a1852700c03300720e9a6ffccf3061137f60f28d4a8b4b163c2d24d4385e6171236fc5a31a861b7a6fdc44f0b6d37e636e8df78bb60c1a6b7c58f1ade168a1ffc3ff0a891a660c686989bdb06346f64df5846a09526f9c6eb1ad936b66d68dea9be308fc17382748d3313a4231855905be08cc23c82550d321ad43114def83c60b546a54ded8ab2118c274822503c20b7c23c81ff0d2e1b1c3094d4f844a353a6f5c23304f937a630d8634937306f44dc4de783d20bc41104de580c6019c1174c95992a302423a8c7e9bc7345c31e4de18d6a1a626efc5990b3a085417f4ddd89fa12322f1c6bf0bc6015a6edc3bb1b9b373402b4dd98d2e1b1c36b4dd7842206da69ec1251a791ae636a86b90a4917962f280568bef1b3c2fb4dd584fe1b94315c6c70c551aee36386bb0a49187e36a861e8cf31afc33c4dd385fa086a6e8c44311a917b636785ec9b9f049c69ec0c900ed1e263c4878700ed17962f280eb0d6617ea33dc0571a7a19ea6e6c5e30d7e19926e5c79f0f4201da6e4c44311d5371e67983069b8b04a403b4dc383c60b7415b4dc199f2154c25e85a09b7f0adc6dc84369b7b0a7c14b80db023a040a6ddc14317c935a62cc8d689b7318e432386889b6f16642bc85c49b6b16546774db385c632c233ac6c70ce936c622985bc9b5f191c31c4dad8c5a1a9635a86a49b5708941064da79b4e1b4236fc6df0c5e16e62c885b90a3a0aca6d4cd170da1352e2ca8d4a9a3b16540988cf7056a133468e4da78dc218bc67b4da58ada13f42db4da389b214fc21f4da186fe13826cfc1d7055d36761718d9b844a0c2a6ccc3750739365e1b580769b2b12742844d618b3a33ac1668ced0492092c6b04d939a7a015a675c59d09be07b40f78cea9b230f141fd4493892612d22eec5dd0c1d363e27a85088d631ac42674d8d8b5e14b421c46d382761b4a6c5c0f7172136262bd85c29b0f163c2b785ba9b0b0f7c66046d38b3a0dfc21e45d78bae1b4a6c1c1e909c119fe370867e9b030d2c6744d7f8b1e13b417182250b4e35f61858d7b8da61b5431f4d799ae613826bbc0db0211104e2758d70881f104c29a840e9aeb16442b885b89ae70e041be80269ae316442d08d6f9aa635b62c8856d09fa16e2248c465092135ae236834b0afe126a6b4c2f50b89359e17b85c49acb11b423881b68d570aa42db46878bba1aac26745d98bb21a1a6b1c6d50d0135861c28383004d34561bd8377004d0c6e2db80e19a2a1a02045c08b063603840134d5f8d461b926aec46f08e2009a2dec5910b79197e35a865e9ab713ec2d8465d8cba0e5a6acc3c3088610ba6abc5910b713556235855d09ee12026a9cd430dbd1a8e36386a29aa307941054d4f83c2082a6a6c4cf0d0a1ad43584d4b846e0aca6a4c11f020116de2c885b68cbb19fc370865c9a8f04a41574d458cfe350e37086d08c371ad430d4d418c361ad43734d3f81ae03c269ec6b30bc909de14482a484db09b429782769a77011c0e58211036934e614582ac9a6f08fc1634d358202160c0814ce98b0233a2699c035024201da698c183032a064c2b082708c630b743184d2f86c60e72696c37509c10006003800107c20c82695c00700020f8c1904d29808e073403b4d2786f21382692c04906ce01da691c13f028609d2690c14b029e09d268fc1c9008e060c0dc46518d9a194268ec5230869346e2cb84f70aba16b22dfc5910ae216fa68cc6d10bba18bc35b82b30996149225cc4b9097e149415986bb0d8e18ca685c59b1a15345e370862e9a2b175c3714d0388c615642748d0288ff11ac23f4d138b061512688c189044607fa687c59b06f210fa322c2e31965176e2ed86449a1b166c1e48d0b86fe10e2220c59b088134162aa84ed05ca168a318c5911a0a17743688d010c62175c37185bb0b7a144c25b85a29a030ad428b8d009a131b8c683c6d50c6134162c8862f0dbe0ad428e85ba9a07063423d4d01856e12fc2d14cff8b2219fc34085dd0bae1b4437185a1096e16da220c37f07921102356c5910a0207842dc82a9899e1b8c36a86ac854f0aa403882a699fb152427585a299f7153c2c54cf98b260f0c222842e99ef164c09882b699eb089428083070b7233ce31e8cf18dc21b7a677c5710b7533b621f8543059933ae21f83cf07a2009a674c46d0366126a673c57d0b91) (q (ReplayFast.packedGroup 6 0x104217dc2fb0a62138410b808885f7104429d84e1042e386c17d4f0599ea0e72781c1e504193c0604080a69dff01cc1564cf586c633d277bc1d706ea3bda77ec56d1ada38ec77dc68f0dc93be64af8251135d3bde1d78ef5842a030c1174ef3807200cc1d04d138b3a09146894ee5848a3b92778c11b020d3bbe0d8849a9ddb188412b46118c2218fa74bc2331d2d3bae0f48eae9dd30bd40f48d690a6e0b3a773c5490b490fee1e083fa9d67139c75945f18be217ea15ac23505a60ad2772c2f103d20b3a1e9c31907a53b8e1b883969dc315942dd4edf82560b3276ec0f70aee3b5276dc4eb0b4d3b662628cf89daf036c0814ed5846609fa769c6e90db616f42dd84b70a261682768c0f704fd1ade2be86b68d9b0b5c3664ecf8aca3aaa762c6890bb236bc3748ec49d9b15fc1a584949d9706342ac84789d9308cc35d4ec7899a0aea762c5bd0b76131c28e82ba9d8714042de4ec18aa6169275fc55f0b591ad62be86b49d7b159c35d4ebb8ac2151275cc18d04a93ade1e184309d6b0bd42e44eb3863e11ea758c2e7047e39cc74a4eaf85ce34da74ac2e71d293ab617083089d571684754cd530b753a9e70d82cc9d4b0dd47364ea38ac211fa74cc55509da3a62750c081004d0fee07b841907f53a7e08c81009d3b15fc24b4e9b86be0eda74cc2e50b513a5e23285750d753a5611f82c89b2303dc6c84e93846e0ad2748c11f020d3a3e31285249d1b04ec17e4e8b844a0c1a744c12505593a1e73f8e858da2345c3544e838ad210642c54e8182360402723c3c11c8d12f625e85a09ac304ec6b04e7f8aa6399273ec2d503c60ada73dc68f0c6539e61e083e49cef0afc17e4e75847e1512739c2cd03d20c026e6c68f0b150ede6e683b699ff15942a48cfe9ce313942a885a09cc7398c34f4e5b8786396a737c379087139b61a583aa9cd715e42e14e698dc6399e2eb8e6589da0b8c2d14cff99fe10bc25e84c50b42354c2db4e638bb21ba42dd4e618ab61aea72dc553088a1b3c67f842f0dc6396a72fc6470cc93976678842f1cb713142db4c81893a0cd424a4b6d99020fd45b64e59893a395e20b85869cab354c2d14e53830a064a728c6710db5393e2d18da9056939362a583c50832350a725c1cf036939266b1842e9c8f10641fc4e4585d60bf2721c08907591a4634886c0865313e4194847e9a870c7c6a14e41810a029a71fc5d70d8538f606d811d020138ee2a5849f0b1138e617382cc9c6f07042f14e3583d20b1a31cc6390d0138ce1bf8e318b8614d421c4e2f893e34c62738d309a87110c6a1869e9c5b181c19046cf9ac6175c3674e2b803e029a714c55d09ee16aa713c4fb0b55389626a85aa9c2b0dd41d54ddd89da16826ebc4771b870f94338869a9b8313ac2d04dbf8a9236f627584471b1a35142d04d8d878a111c6b3c371085d356619783a09a870f9433786829a7b0f2421c4d31863e11da680c1d1032533d6189834c99df127c2c34ced8832161a34fc3710d3d1b862ca8dbe8113010c04446d5853e36f2367c58f1b8112ee01b8d30897312ec25c46cd8b1e3402363c59119e91b162cd8d8c8d7f167467646bd88ca385235bc5991a851ad62cc8d668d6711946ee46b1808e375a357c1d71a791aa62ca8dc284ef047413b46a78b2233ba34fc5931ab100061ac8000856f165415b447788c611da074c02d01d11236232848c831f00bc0c7432380620c8a190c03106410c960188324812300ac04840f9807a03e204fc03b013d069601f81a4834f00fc0d341a3807e068a075c02d01d50ce602083388677010419d433780820cda19ec041067916ee2c885ba891f119424746118daa1842336c6d50cd91a5636a86948bcf1b842f346918dc21a7a313c6e10c4d17c635985f08ccf1acc35346578d66199a32ac6b30cad193635f864c8bf31afc2fc46478d7e1952312c6470c49185e32386168ce31a4433846618d221982301c6910c051a5e35a86b08d1f1b1c36246218d8e1882337c6c70cdd1a3636386968c7718ec346464f8c76193a33ec63b0d5119a631d867c8cb718ec334464b8c76196a305c68f0c15002e367800a8c0f1b3c32545d38d9a174a2f4c6cd0c0d149635e85248bcf1adc29244cf8d5e133a02bc5e900ad17862f380568bbf178402b45d58bbe015a005c5d5001518e631c86470dd616da340c45302620ad42918591056e133428e84c70b6e1b8c36a8681086d0ace2ca82b28577165415d42b58b2a0ad215cc595057116862c785a08b53163c2d445a78b1e169a67ec58f19f910ce2c98432886f164c21b442f8b2610ba218c593086110d62c9843488f3118c23c447b88c611ea6a4c0451a91388e27a850e9c4313d47004d898b32362269ac0451a6934fe01a8d3e9aef01146bb4d5b8b2e356a69bc59d1a6d06d602381b4836f011c0db41b9808e06e21a6c049069917162cc85c48b8f16642e345c38b32170a2e4c5990b91339e2cc8ce6832b00dc0ca443d8b3610f221dc59b08750b3e2ce82ce8873166c21c443f8b3610fa2d7c5970b5d061e2388186893711b424d4103808a040a082c045020904260228108820f011408340a78086029a04cc033013103c601a80f082030114080448188d6120224cc46d0931125e2368496892b11b424a4193806e064a0cdc0370335065e01b8196833300dc0cc432d8072) (ReplayFast.packedGroup 6 0x40e61208026a06f0dd427a84e0a06b13ac1b88447072939d62ce8e74a0670b847038e3f1c753da616a8f68a06304dc0998d5ca05f11b42ce82c5060235e42c081b1092d40b627a837516a640ae7a290298186022273cc4491cf13ebe27b8fae873f0e7c1d184f91f59409e1228e34a04b180c3744ff789ea07646cb839c9b0b361459a4ff186ae0c3c7fb4f3d821a3cf2003c0071fe1408e08e8289020140861d88b531ffd407e1958fff062a0eaa808c0b7202140762788480a037125c1a650198722405e03d80ab0121405627c8480a0270d9403b501180fa0244807c5f30cb7196c1da500d8c96015a19bc651066d402e23e84b4a01304a4156500786d60cba802c3670699400e094900186da10a275dc23d1d753ffe189836306553ff605b838f01213fee05b83910c8f01f404840078cca198c32385ed000e3fe61a983369fef0fdc19b4ff581ae040a7f9c1d51a49001e003809084cf003c00b8076802b003400a807684bb099c12e85449fe30d4c1da4fef872602427f6c31506593fae0ed84b49fd303c412f82690a893ce61b58f389f4f07247d34fe7852634ea2f2c02d0bc93f9608f8ed69fc700cc06280769fc315242d145b983c616e27efc5711b8e355a7eec317066137466e8890c9fb713c42844f45841e1382102c0cf07c63d120fec1fd097e08122f0c03f06aa122c2f0860b034d3f66067811507be19a633480ea9faf036c6a44fd583b6074c24040058caa364c00283369fa713d41d24fd193a60c0c4dd4fcf808a011c7994fcd934a274c1288952815b02b44a649b981c635721adc35b143e0d5c51649a1934226e44d74fcb817e3c027e4c0bd015e253278dc2a71e360ab24d0c1c5038226821adc35f06b6285a7e3cefb1ad93f1605980bb12613f0e26c83aa9f8301cc03a82ae9f7f22d424f88b29f7b11ac23681db096a01cc157419788d611c40cb4fbb9a2e18727dcc46b08da236c24f88d89f6f0db425a4fb58a6615047da4dd789ce0c7c6eb4a3594420f8451a499b932e0f844cd4e0988d611bc1974dad8aea38240d08dac9f6b03fc14d4fb38bd217520cbc1d3032d3ec62e585c29f5f15742d94139827204d4013449386ce124a33dc67b084519a62fe86690845124e0e784929f5b0c4c1974fab823e10147d4c3650851102e1bf83ae881310242058544839b07340dc4d3f823234fa7d3c1830325092612481ed058d3e9624d8e4b09293e8e24281d508fd3e860608e409f3f0de421e4f9d878a10da7cdc6a71b9a1b92179c2f319cd3dc618f8f70824b076c09282ae9ebb3d743604f9983a6066a7cbc4f31d7f0ba475f4f958d82162a7c9ce550b6d3a3e0c68e8e9f23368c2704f8f8236040a7c6cd4508693e2e71f85869f130d2c7668f85082a126c6a481cf004206d27c3c11d020d3e161a5857f081937ee2b78dfa9f07175c2d14b4d82622d327c0c37f07553d86274818d1ec13dfe0e8822e8d23161c348848c9efb355c26382b29ef7188434786bb04ae0f642c54f79848a0b1a7bbc4ab0a110e2e1c582009eeb3bec6ab4e8f9e2e08cc7474f739bc21a127b8c477072a1986330869a9edf07540cd4f6d86d60cca7b5c2330bcd3da66f78de39bc60c1a7b3c23d0a893d960f182b29ec70b043724f6188f2162434ac6950d853d7e12180ed04e13d7667885b685230a446a440fb8042006c07d8f049eb7037c06e85449eb3079c0d7821a9eaf008400e80c10236029c0d681009e77047c79d43a7874e13541cf4f55849207b41664f4586a20c3c0758f45064134b6197832b09f234b27a9c4d709be0e8a000c00101213d4613280f09e9f0db425a84851e9b13c425a4f3f8ac21212302cf3f0c093d2e03a8efe9e933d140754f478afa170a7a2c64f0bf93d0e31e83088a6f16040d98496853b157c2d94295853a14dc14a4f4186ea0e8a79fc5e9034919b605f866c9e7b03340754f3b880a040a2f8c5f101d53ce623e832e9e6f069c2f486048beb17b42fa409f80f6027a2dcccf11a2e16e279ac63f0c7a341c67885b89e671504299829a8a3314642908f319aae3cbe68482b29e5b074c0ca4f17846609526cbc0391b2d3bde6c980570c02192c07c8009066d3bce1ae80bb1bb53876171859d0b2e356616f82d5102519b60408098850713d41ba8ef307560ebc77b850d03b60a0c2ce85990cda3494092845a8cdb028c17f45c18792104217dc66d0d850a0e27a837507560ebc77b850d03b60d9c78b84e11ab212d414182170b9e0bfa160c68f0b110a0e10b804906ea3bcc14182c1054e0bec2b085c11c3638726acc375075e13d478b84e1042e021c1d58ef70a1a0d9c1a384ab1ab202fc0534f2b878a0f044724f298a9615942c486c90d82378467884771e4f12dc6ab4f258ad615a443146118c220c1a791cdd908ed3c862c48f1f8a3a0aca78ec28b050e125a1dcc12104c20aba1d9c3b300a20ee278bc37509ea11b42358f1709ea3bdc2864f1b824209d278ccef507593c5e0ed84b506d60e7278ac3df01d5377e06182151bbe0222789c289020d3c46036806b055d3c3e144811d05593c3627685530b453c2e2a6854f10593c1670c84108507021c26e82830516012477980a700d602fc15783a10ac2386c67a46b38ada35b46af86b285f70dd41d7846b00923bcc15382ad0ac201ac08e8f0505f63c2629b8f078a86))) (q (ReplayFast.packedGroup 6 0x40a4574816f18e1272623585cf0ba2141c282859d1bbe2724235903711aa13bc0ff8189076231267ff8482985717442e7808b107e20042a682df044a0c1c32186410c2a1a3c82f891309e20a2c28643198b9e1744400808b107e0b7c112854d0f5e1eac09981370276357418386430c821854347905f122613c4145850d041240f418c8d9f15d23174638814302d22f5a145c49d09560a2a104c07100d608ba045c23f05ce082474a82cd09ae136c26f808b1bbe0eba60fc0c701312b8e2e785d111aa110c615408b85ce08fc10482cd03de137c26b85d10b9e3d543d787ab0116167457180ed004e307c46a839d07460c4c04b8e42983f173c2e887af0f56358448684430b9e1744400822518552b8e173823f059a135c13682710ac2418c0ea850c8413173c2e882e70f5e1eac6b0808b100204cc09b8d5d041240f418c8eaf1393137c1d743199002078428385050256243470887af0f561674162902f206e138448a88d506de119427f844309de35342fa42098ba20b9c2e787af026e1eac0998d5d1ac2243411f854d0b3a089418c88d5206e0dd40f682c50412009a18cc12b0786110c27785f50d0619bc18b80e5028a0fac627838f14f90c5e221826d04e206242b09088851716242b389148117173c2e88801011608943d787ab1d5e0b9c6b08e9509be07b40f7890d0266009c104903d075d08262e785d1075630fc1a284511201022e2e785d11002089411f87af0f560b9c6b0890d212e0a2c14482a30542022c1668f5509ae07bc104845702fe3c1484a8077120214341b58451189108262e785d10f561ebc84b828b05ce08fc16681ef09be136c26b8f550b3a055c0ac80ed1f36009c18c8317017e0eb2045c5cf0ba2425c15082a3050e0a2c17387af0f5635844868e1110020784112823f0b3a04ac1628133026e357481b88d5088617d434485db061a05dc84c8f1d0b9e17443d781370f5604cc6ae82c502560b9c6b0890d1c220784112823f0b3a34e4270808b02ba025c33688d5088613bc4e48ae30412307a78ec4e30a0613d478e88d5122a13fc4e44d398b9e17443d781370f5604cc6ae82c505ce35844868225047e167469c84e10a1a022c6cb8d991c2d34e617387ab09ea13c470b82691a71426615082870516173c2e887af0f56141411784e1018e0574045c2651f36061c04550978b9e0c0218bc15702b23e6c04c8317073942560eb822ea097036c8114c7999120f7c1f18c7898c72ba40b28b6495af2b5c5ab817117e92d3e6318b4e963f2c741ee8b1e969f2f745a78171159d318e8258b6b02d22aca62bcb9317ba05b45a74c5388ae318c1ef8c649627115c5894c4998ae314c1ee8c48a12701b403582aca12305fc044508f82da2d7a846cc2d02ce2d7a845c1e905952cc61f18b30873714d421f439987320e6c2705089922630a62ab831f211217d61e183710869027e2fa809e962730ac61483df1625309e62e8c2706062f5a313c27f0c4e1b02844cf7308f5420e811810101de09c269cc91311aa34e48415087862a0cc2842c1d70559420e18f8443188d34e611f83311fba0ccc0128e7500e601d40ca8d3904dd2f8657b8be102ca2dc24e4c3c308860dc44e4907ca1030644013502785e2409a739c315065530ee73982c8962b30f458a83df187541fe24e818909010d260248349004d41f66a684349c87136c26f8e42a0cf419c21c49e593ca27842f34c8999122c841f08c7aa0f70f0c21a42fb85f6161a83ccd490829001e1c88006a0ef164c1e186b8a0eb0ab41394fa3890a3e8c0c94d8788aa361a724c4530b7537ee6fd83c5089e3924371462d84fa082c30d862ca0e714dc838c49d0b1141be0f381ad030d41b6272855108f141ae2b285490c7e18f42eb8cf11e4e168a1c2c383027210ec21e83d1070a009a1e7c1b1030d0e0e1e78383087141a601b8067006a0194156826c9e373c6c13750678a7e1382832c41702ee116a831cf5503294186169818d1eca3eec6fa45dd8bba3d9282fc2df044a0784709505d85ae168c3688d170ae2352c2638e54a08f1b4426390468dc3114c09885bd0b76131c262851b0dc1416e2d18d530d4d41666828d531d85415e1e48e6ea0ab091416646c58b62135436250538c2e1b7272ace551aad3d9611a82d91ec941462b585889fd311b46bc4003807a000a753c59d1d4d0aa62c882a8800f02dc00345e1838217827cdc1211fd13d862b28f9a9e9f15647b04ef3822e3bca70dc59d1c3539e62a98e788b730b542dc40fb80ca03ea6a1c1db1e9d1466260851887f715dc1fd463988a618e225dc5571a8507260e484ba9d7711ac75d46cf888a1b3a71dc5671c75402e1b484289feb047c805400583aa001214ec2ed0539046608c8ff49d6b15ec75a4f5182423d42148c0dd05213dde2788f769ddf1604777409f8156027a827c1d103293c4e08e8f128d7b15b435e46b183961ac27d6c3631f5941362bc85c8855311941548d6ca09705940b38af0a073090c81c50498c6e176421a4df58a9e37d2334c1150cd1411e68b82b2865312c419450459ffe1252798c4b7097e3cc2821c581093537160eb8dc4a017101c0824ef78d7218a413e4d3b850e34ea300c2f1045d00161b5900a80073bdc00280030c0203e2820c50d207f13541d74f15819e045478a503d8186390281dc21709c1) (q (ReplayFast.packedGroup 6 0xadc81786370d421b0c2ec8ced086a1984480428b921a04c427a82230a1a078c14582b6986f13a423b428b8c661a3c24e854d186e0a2c4894c378c661a3c31a8de10a9a13a423b83dd0b192b8e6f78e7b20a119861b784c51d4a0eac48a83350ace1232267c15f04fd0e2e3308ee2871317442e7808b20c60e2483390891bc50e2684485cf11aa022c83182d503c613bc1c485cf0116418c84e9099122613c43d787ab15c6429a1c4c5cf0116418c0f19089213a1ebc3d583890a0a141c69d890d0716244c2b090a08717141c4008595099d0e2604585cf20c6200446a84ef03c60b54844909d0b2a42a44868c371226310424e84ab122a119427f8ef70c2a1a5c1c582010712313a77bc635212d0e2e277861507161a5a620c7af0f56428a61bc8d509de1534239831f186e12747b68477188a311c34e83911ded30de61b8915093e0bfc6204c378b0212547ff82ff186d42a604585cf20c634ee62988d4899f2354273831f0f5e1eac2a684cf121a42a43648de108ee127c48a85811a7542a63d787ab1d0638ec48089150b0634ee24b81b10709133e46a84e7063e118c22183711a76245427f8e3b0d1e133a69dc581092e12540d88fff197234ec63d509d8b9e022c8318f6910ed426684e90991219429e48690a58b364122844c5d12111427e1e48544a113422404585cf20c61eac3d788d5044a200416a81e309de427c486859b2132244c2789048a147158427890a1890206441c250998a9a0c7c0e49098a13f173c0458c5320c54276221854d063e072423b8693213719fc68b8d1c8393127424f81c89dc7110c771509988ee1a4c6f08d17212f1b2415b8ced0256110448050898ba2022c2e790630a9a21dc2b590771bde18cc68b868f0c7a162c8328308a0ef022c2e782d520c5419e2e8883ea0c717444564ced8a9a33b2824c37f070a079c833503b8a6e242a817cd631a0e10d426682b69d0715347414d4d8a9a35327bdc5690b1137d61698df4865f0cbc1d34f2583660a5a78ec58103660a6a14ec4fb05390bee2a6848104e6127407282fa99db15a46764a87950e0e3454243e98c2a080217dc2fb07d13c1618e8d989def185c1004de385aa378c7b241f983f20e8a764c66d02a937de7d583b09a9b11942b390769a7315e424b4c8983be1a5a63cc54d1ef50cae1b4832a8beb110c2fa4b1f98f22c7c6444d3382ce0c22693c37520760eba629c2d503c62b8a615cecd112d30a609e80d902b9309617b8ce69627025c04a80a695c70f0c098844306e2412467b4a8b86fe10f24f2cf3f13ca120253acde3056d27961b5832a8d13023c7a04627804604f20e4c5371229022e04585cf0ba215340e482230c4e20fc16f86891dca21dc153856b04660c1c320863d0c421a3c12b858b07b20f7c4f24689907e04ac16f81e90b3a04cc09b813b121a29d446a84430bea37dc3444a758f5e1eac6ae90368c4f022c0f4823f1c7204ac2e885cf01160724282822303d21ebc3d5859d026604dc09d8d5d121a13841e1836f0c4e10d434485db061a05dc53a4a8999060e3c5454a758a9a0b9c81388770ad60dbc1e184350d061a3c2c589d7882e116a313c59d088640dc46a447b89aa143218cc4f51a4d07e61b784348393173c2e8808b0a9a072441f81f9121a04ec772844110ee24047928233083203dc313858a83f317442e7808b039220fc0fc8a890a9a164c1e1847b06323b9443b856b0466143424e869920a2244c36184ab0d72119448a43198a9a11ec1e1859303d21ebc3d5859d026604dc6ae84e106320afc10d819d13ae21dc0d68d7293af15ac11989d71ded0c660f4859d0f5e04dc3d581331aba13841b7812b0786164c2a6902713a229d443b8b190ad608cc18c85e70d061b0421a83df0b1511ee27184f509e22354489818d063e30a423d812b0d3a3b943128f1710ed2a2641f81e90f5e1eac2ce82a71dca0bc40958133026e04ec10d8d5d121a06b481b8d7311aa138427784f1185219760c6891283f30b7c41f41c98b9e174404581e90f5e1eac2ce823f05ce0b346b0812b026604dc4868d5d03f219742708c2b14ea2c6462981c894eb30940a28c651502110c0fa88d518020ddc1d386859e7214320e4c08b03d20b9c11f81c88cbb0f0c27184f509e230a446a891308860dc418f84350d0a1a2432f85db062f0e5c0fa830683f317442e7808b03d21ebc3d582e71ac2243411f82cd026e04cc6ae812b0b3a07e418b84e1185629d4589865c94eb17442e7812b062e05145718a7506ee0e9c0fd850d1e722fea32ec5cf0ba2022c17381e9047e0b3409587af0f5635844868317185607261368d390392087405f815c862f0f0c27184f509e230a446a891303f6110c1b8831f0cba10d20fcc5d10b9e022c0f487af0f560b9c6b0890d047e0b3409581f9060607cc0fb8c2918560c5c22b8141027e2a2c54483df14950c5e2e785d101160b9c3d787ab1ac224340f4823f059a04ac52f8145062e34e404b88d49857022c2e785d10f5e0b9c813909318560ab474480731a6634e604581e90b3a173c2e887af05ce08fc16681370f5604cc6ae90371c2d30ae0ed850c985313d427888d512262ba62218c28939308246cf43198ad63b22045c08b185608246cf85050632173c2e8880103c220fc16f82250b3a0c1c321861520be244c23589c9174e) (ReplayFast.packedGroup 6 0x272604585cf03de0b8c2a9859f1cca1b6436e86150bb6283c369888505de11241128c65139230ca507c08b05c613b411281e10402023c0f7859b0b9e022c18581771c36221417f8449141e30f428290290815386e09d82e702b1132668b8f6483df386c27a808b03de0b5c2a98e650da2345c0f182b30a3a1322745c58707ba11da70dc08b03de0b5c2e78553215216943688d171c363a2c7b288389d17022c2e78e1b1192154c0f782d7215216943688d170db237847458def10da3af4483856103c6154c16b85a50da2345c36b868f0db21854159851d20e2078c27582d71a213af6698849d093e40ea745c55305ae169436e85db13c5386e045855303de0b5c2e790a920cd35fe25585369a5f119475e4d1189e21434240cd1109011d3624f88d28b0b19bc2a9858f08c634c418f86bb0b0a0f92264c6dd0bb61b5c3478307215e16220f7c5cf0116154c26481ef11421d341718e650dba176c27a89e3204e3b940a48f4093c73a2c3fa484b8dae39923a6c55305c6399436b86dd0d1e176c43684f5216107be26481ef0b9e1d343a583c30116111427a85530b3e212c40a82e10b4a1b5c4f1866f05de31947e084f506520494357850c9097173c1e1808b088a13d42a98e650dae19bc6bf884b047a1d3427a83751e82366418e83e507d6105c07283ab08b63eb4697817d029e15847f182a104e135fe2a98e650dba176c36b868f05c642c20f7c1ef099107e62c18e1a83df0f0c045844509ea154c0fc82e30b4a1b5c36e89e30cde176c77290a10aa611142d284f513c616746bf81ef1ea60af40a78097177e2f94053816115f535fe2a984450b4a1b742ed90b7216908361128d7f041a058c76c50b78612058c51b9036a16b11144c39036a143091416684df073a0c741f580e502ae42760bb83088bf317e433249e38da219fc36b866f078611142a9812b086a0dbc1d1839d02820c7422d841707c907e61e1808b088a13d42a9909d054e0b8c2d28c650da219fc0fc8bab0aa611142d286dd0bb61b4433f82a718ca278c2ce8c6f06120af4270836f214107e6095814903f14276045844505ce0b8c64b808b0aa611142e782e30b4a1b4433f82e7140208fc1e184f51876167409582c5086a0dbc27044c98b9e022c85484c9216a4274442855310460b842d286dd0bb60c1c1118225216e1f6284ed0b50992022c2e790a90aa613ac2d086dd0bb64274450883905c242e285dc11d1b3d42e61838223044a1fd485bd02703d20bc4772821b02923e9c54d81f5182d42d6264808b0b9e42d444282e7204e1f6417182250aa637e47324ea3893a3a8a85ac08b0aa6173c85484eb0b421b742ed84c9213a228417390270fea42ae1718e8aa13b022c2a985cf215213ac2d086dd0bb61b4433f90ab2131424e03684b49d470c7418f88a709e23a8a264c5cf2126022c85485530b1e0b8c2d286d70da21b74315867f0bb60c2484e88c910aa208c2b58ef70466132413f815f20f5427604585cf0aa6169436e85db06121b4433f82a7213a378c436509d8116154c2d286d70b9e163c84e883913c3278477b509d8116154c84e85a4a1673ffc23f50938116173c85485532126228444284eb0b421b4436e867f0bb60b8c84c50b1a0a20c1c857c49d04461432849c08b0aa6173c85490ab0b4a1b742ed82e7047e41a461d8133026e0c24183817718ca424c70b80991ea22a4c0fa8c10a15b351473850ab85c6022a854c449088a232268ccda91ec912e616b858f046e15dc25c8d190b45429e16b90668a43132c29082b2a14b111475b507b888a41ea851c23f1c713b462bb8ed0a143058c67c509d8dba176c368867f2133378c184432988b6055c20b8328a12f36a4732508982d62c0a83bc2d720ee3ecc25f8fe0a0ef0b5c2a9856b046e352c7d986331fc21a3c25c83d50b1541be2a9844520cf169468e86d0a0cb0b5c7d94d1d9a2e19fc16b8d1ca0c7011c024849aa05f04ac3544fb38dba176c3688d170dae18ac267c56b046e3a4c26783089a3b111468e4f21825610c277bc56b046631e2106c16302c210bc266820c9bc717d40b1869e9b730b9c6b0423984fe0a0411c803f1f66069269dc13b0881310606780e894eb00b401883ea8d43159c2c446898f863b343e44389848e41ba145c1310bea36e415a41c986f20eaa045c5d10b9e022c83181c920ce0a2c6f1432981ca0f9a15bc1e5056d0bee2b083288393173c145808b20c60bec7b4887703c641dc1c4854d0d12244c0e486a11dee29d448646898b9e310428382fb0516022c8319077071213d43d787ab0ac212040c490a703c633dc31a86150d1207f2620c5cf05f60e2427a87af0f56429c2e7828b0116418c1c481e309ea143424e90770a9a29d43508913095624542b381310a9a0adc3198d170d1e18f42c38c37a0ca0c2a53ac63519ed1a862748de10c2a30dc100831d011e0e9a17dc28b20ee0e242e784f50116418c4008f6910ee08f4350837920ae0e741d18901063a025c1e08569083229d424e8661212a08bc0e581d105f6244c7d6849f0932245253ac54d14e90bee2b082fa8d43173c145808b20c641dc3504a7583ca0c1c320863f0d1e341c79046a1921a04c440081e514e9198627a850c851741dc1c485cf0116418c27a822510021ebc3d590a5121a13d4111850d093a078c14581310786)))) (q (q (ReplayFast.packedGroup 6 0x22143b3876b119e358423188c90b260f0c16f8e8ea27f208c89ec08b1ab533ae6758594a20742cc36b4dbd88a236f2877d06d1bb239c2760c189093a3552240c4f11d8212ac2405097819a1792571cfaf15c512fe16b84be9f5f15246f7d0971bdd2b8e6da8faf1e162b8a861c3710d2d3ebe6da81ef15c6152c47988ed05da3eba6a5c5491f221b0c25fcd070bae352c25f85a29ed3105c7c84181837a06026c1c59d1b053d8e2cb90ee9b43166c6d043198b360c6207dc05d01f53b2e27890c29d67155c7594c818ada3202698c55322050f3e2ab8d30848f091c1e746bf89d23b2a31fc5cd0c7d1656175813b059a14bc2ca86be9c0b152c7b14ae39b6a44f42e88f6915c613cc7024d09893e342471d513d83de23ca34ac6951c7538c608985e48c7f38c431f513b8a4e170a718c4d51c6144e62bc8494a2370e8c1d38377200e363a7fbc4f50a123fdc28741538256054a880c45f08b244946e750af91f2110c46045af85da16ba840c5cd1c5113de27b9080a0ef3eb424a4fb38956120a2cac4d50b6514862e78d8883df0b5485782370ad616540f78db501163624880854d1f6641dc29088f8a0ef153483b510183de3ec62e58e9389e618fe2d585271f6107be0f782d51b6a022c2a6852083df18fc16a90af0a9a36d40f7890c8c7f36d404582b104f213cc2d5855f054e4402290c56b046e18fc68385211d260efc88d50af9b6a022c1e1854d0ad608dc85745958a9a1652857c5210c7f18fc36183091f2211760bb845c865304ac1944e258afe38926dad0af1b6a15ac11b8def05aa18cc68b862b0c7a34cc13f4d098d2a342289bcdd90b4142be85786e2a26b13cc2e885b0a2670b4c12a5131893a3a72897c31306593b1e6838d631d8d44b607b88dc9e4f1b0c36085d719e23c9a763cec7086d16be2af85ae88bb105c22e512b8a9e4142894c68f0a49449e0be837f1a1a0eac7d48458a24b0db46c7512381ee23e2890c66d183e0e041d74d098a96139c23c46e18d023424370511f88aa23e2541cdaf0dd618dc2ec83c5089e16dc26284368c0b31ac6378391150506060c08605031d447627985d10a1d446e095843a9c4b0d2c20a43d587aa323a6c2c43b087a14b4712437b9b0a330a04ac09506f60e8a88cc4f91a2a009c193839c93cb13c42b089e4a22f3cc472a4d918ad610642288d9087370dfc1cd85c2a1ff0fec22a867521fd42ce310825486930d2424d509380de424a24cc4f109561262776ceed0dad1266859849887f711541fd511589e615748224f959ed63e52760c4f11d81444e0958d0ea223078c16e91071b520aca75fc2e91a6e135c75f4e2f8a9a38ba887c58109293eee11a81e3031a0ae47dd8258886316041fc40e181c210c2886c6bb0d0610ba885cd170d2516b62af82ed0b5944263718d071ec93b06255850a9d0b0b747428ec088ff13c423f4f279e4e16827beccf11a2e3df283dc297033a127c35e4e599d9a39647c24c8189fa124225ecd630bae12f483d43f98ad210641e086750d1e0fe46408ceca20f0b74786510582ae0574041813ca20711246e0510185fa31d287fc6e50d4d41de83b85a4a1fb3db428650fb89e6172c2d550f98aca31e24f2d08113c943de26f843ea1eb159487050f38a02435a878c037006a09d2877c55f1ecd4176276905ca15735ec85550ed825611027d2c34b0afe3e92874d0e91c9143ae2808e549dbf0f0c2c986d70da21aec33f82311dbe17d218dc31b0d3d43a63718d6308a61a7a873c4ab1d9943961e18ec4a08b12ac822847e9d8b04c42298ec50861433e7b6850899c3075c7444b3d967a33841f08cd08997164426545958782433c290c5951a0e1482871c44f1cb543862808d56a1bf160424b4d4d82763b9263cc2df0d8d184616f905f044a1842320c1311cf90ad62b285910569149631986408997132c29286bb1b5e19063728f7c8a3335b46a686e2856b08d416982b518f2132e2658518856b0b4c31986410dca0ad418481631dc143761739026a1b72be40b48be2a1b30f8459550d789da0b8c72a50d58aca434e2298e5aa1a3072c117502da05a388a867c6c31d05433609d8e94a19731e436b50c98d1e33b2863c2eb0b6133ae09d8ceaa18b32cc57c817116e5148629086b8a18712ac28650c189ea3d0285ac23f05ce42d285fcafb16f205945f24ae182ca2b8285bd0b71f2142f616a82b2a1730bac81350b79ed61b0285ac2f51c693dae2b58f6a86670da419950af9a0e37ba850c1310be9420601c803709090f2e23583ca93cb42044f243cb9cea08fc1e58ea713ca04dc0c88e18a0cf0bd462e5065893a3b327c8c56b0b1512ee1e184ba9d4705c45a04b4f9fae2d3a743d02f1515278602d802683df41dc83285a4811707bc0458a8a8fdb04ac743408b8256022c74381ef0b9e022c2a987ed13c213d41bc90571d46226476cce651d7b283c36b4ea38b3604ec0f48f9093c3022c2e781ef0fda154c1718e650dae1a3c75189e11a1a3a0c44c49e18d1e163c09d8ee508820a9c74188c31062219422489e09d47154c73286d71c3622147518d0d11313a8e347866f083233b47518e789c3704ec4e4c1e921451fb60f785cf0116154c4e487cd0276399422086d70fda283e3478e829393022c0f782e30aa6272427a83790746023c1f4c4ed1cca08940f083e90db1) (q (ReplayFast.packedGroup 6 0x36e20c0c5610b8a022c070818105fe0b8c13544878bea3514698426b85ce1e843cf8d61120e111465841818ac20f442e2808b090e038410381b305e2229c16b826b049a14b429585290a4e098c12e8c130302308a135c24d18d23084135818118111fbe29785271e4917162b080e10116171445382e705c6326a2e2c08b01c20b5c64d826318e90f4607085c50aca0f442a390f28b8b17142b080e10fde0f4404582070a5a1fdc17f8cc48fef111468589068fdf17142b087a10f3e03843fb84450fdd1fde2e2856101160f4448884ff0ace11943d0879f01c2163c2a3852b0a52377436c82e71b72241c81688cf09d60dc46448ede8fdf36e448347d583de226a2e2c5b50979104e297852d05ce04ec87b82cc87a315841e884130ff612f6045913a88270f442e2841301161ad2209c3d10826038427685611dd612f445346cd89ea360a2e2c41307a215842e28eeb0e8917161e8852701161712209c3d101c215842a3852708261b3489e87448d9b03842b082f7114e13b425ec0e105ae15842a385a30da2345c68e8e87120d104e17882f510e22444232856b011607a470d90a305ce241c0958445097a1b0c828849d1b1e44fc46743d181c215842a3856508260f4470d90d30aca240c247c4fd21ad0f462b280e10ac214b41e88d6d0dc6175c698848f10fe434c737889a891f175c88380e087a314b41e882d70dc2240c24786e31a0e175c69886cd2226232a271d06b0611123e2968d6d1a16240a209c5610a5a03843fb848f0826114c3f744138ac203842968e6f0faa11242a38412891f159472d8da50fde1b8c2eb8d311cde1f52100c0c1014d03862b0855f11d6149c070913d122503862b0855f0f3a241447580e10ff214042b28e490dce186c87488cd03c236ac04d8b5281c3157c2b080e10f3a24142b28e490dc6341c32088a505e2157c2b0856511d61e744828e490dc6358c22980e10b6a14ac17e8eb10256123c75b40e1840215842af856511d614bc271886f03de22948668e9505ce38d407044e3840215842af856511d6138c45290cd1d2a0b9c81380e1920a04ac3fc83c321c2114c07044e38abe08042b088eb0a5a4394271479d8a5a342a3ccd12708bd08062b0855f11d614b429582010a021fe424784e39a162412247c443119a13d41ba8d83114a0b5437042018abe15842b2820111fa11542db8a0f0dc908062af85610b9214bc24788a515c60804437448f9d5e43341738e3509ae137c4828443119a0e8c5898b528403157c2b087990f3a15942a38d570dce1b9430a861b0d4a1a3c4088201091e09a42c4858b038e107c21083df165e02f46ed448f8abe158424782250ff1123e293852f052e06742af85610a8e41cc487848f093a198428688cd09aa110c69e89048403157c2b085470a5e149c4238297033a35443fc9073121e30e4247849d0cc2143446684e307220b540f18200908f151c134858b082e2c52408c5651aae1bac2ed822305aa0c1a3e4c87f03de21423a2c87103de229a2e4c5270b9119ce1e28131086d19162da808a88bb0f4445484f30ba219cc45586450aca3b84372868f0b5616c42af82d1102233ec22e8dfe8ce719cc44a864507a222a444585cd0c7e22742d790811022228c0c68745110213ec2b487479b2a3d3a3a2c69f1ee63aca339c5b52292222a322c3d11152191433989e88c8b1914455867388aa114c44a8d0d1139191631f8e8f11390f464f6889507a227a422a856f228222044458e5b113a19142db86e30bae39fa322c59b0e8a1d1c28087c909ea41221e8c88b228222044f6889507a222ac22a856f1cb622747cf845f028619121e8c9ed112a450444083d108a2227473785350b850f464f6889522822204339889d1cde0f447a381091b16211a339c88b13da2254367867311163d1c6c8884693db27b46aa91411102415c44e845311161b3c3718ec30f9227b427a8cc71486290469349eda282220482b889d111627a422989eca283222c69886d10cfe450444e869f08a6114445588952293022c6c45147875645161b2834ca283222c69886d119e20dfc4458d0d0872225429a8d87115644f604585c29bff37fc770507f810a04f277bc5511cc93a3e2288d8911292c1e5838165172133fe2a7858893db0f0c4f68cfe9c4f14548284da183ce36826aacd89115527b622484451102415c44e49e98116222a44cc4f309ea220a425c54f0c421a3c78b907f225520c61ea882c8d9705b45b443d595c63a3c41883d505d6205234cc3cf063e0e2a2f3c08b1c4d0f564188e8f04f20a9c5718699093a08cc168854d0ad60bac4258f170c3a18943658f91011627b44f483d50bcd212e0c4818d1aaa229a34ccae305d61a64453808b1c5120c60458e8f05a2153413c82a715c644f42c789e9228220c440a88991dee1b5c67e85a5110a111482b88a0906327a42c782d10a9a20c477b884a906320c469d88392287111464751418a9a3b62733ce670d8544f60458e8f04f20a9c57188ad107e44f411982d10a9a27b44f48f6b216e187412b83df191d44f61e183c1121a34ec4804e8f811609e41538c6905be3a3c41f8279054e022c89e513f9dbe34c289ec2e318d13a3e13c82a715c63a3c89e88150e3e1c8c67588390886022c647513d84f20a9c04582df18d13a3e2a68ae30ad644fc045913d1a36) (ReplayFast.packedGroup 6 0xbdc3e741c98f3a072218bc4cd1ad907260e48453072e07242b280e10abe151c2968527062e1e443ca845511f227b44878908862f2c5428087e1039211542a380e109ca0e5c293831720c61acc6c08537093a232c171848f11750c5e58a84fd098a1f842a380e109ca0b8c73288cb20d61b644628de10cbe0c7c22483171d651ace3f386f913d90e5e3598565072e1df487086e30bae1b9434781c908aa114c3f085610abe1e8447c8d31108e22ea359c3970efa072422987e101c215842a389e90d650e5e0e4845508a603842af8547072e21ac47c849b148224223bec1c908aa114c07085470a5a149c3dd87e71f1229043f843978392114c22a87e10a8e159446590d709fa131407084e516260c7c69884490db23c9c6f0865f1d660f3c1cb8395005e129425380b70f1a126c3be8b2f10bd1e363c68869165f376c2108f90962b15942a390d6962722ec24d88c491fb106447e4a41893e2332507c4451ce127b629688a293d31394103856521c21b9c37286e31bc21a3c2eb8e711a623a2c24f884711891ace0e4856501c2157c2a3852d0a4e242422a90e1093e1acc47c491185ae395247ec31f1a62394473c4691893e1a42466cfc720a11fde6ec8d308d6723f435947e1919a0b8c3ce87f701c2233427281c90aca151c70386d70da21a3c67890e10fba113c3ed87a11ade1f823fbc79d0392159407085470a5a149c474849b0fee243e24f86b31ada23f619a86e5081a1a3c72b47f788a6238a24dc52d0a4e3e141a58ecd1b021094213849b0fee073c13380a3076123a6229845511ad23360e4855f0a5a114c47448cb8ac22292455c203016a07fa3f7c67f1cb913367058e2e8393072448887ef119a3b843718d631d6e04ac2af85b511961a7c7588ee5078610bc262836f099a1b9c30d890f11fa1f5a0e4c7ef1196072446685610abe29043718d630d3e229444147ef919603842af8ee10dca1fbc34788ab1c762422455c55f11963b843f786e50d1e23342b2852707f2283a3f7c41311960724466856501c2157c293889f0fde220c2dd86e70dca378471783cf093a22aa488c5650b7627b446588cd01c2157c2a3852d0a4e1b9c3728de1091a27a4589838708860f3c484849d07f2244424a4b138a8e038446688cb0dca1b9c6f089e913da1a3c2b2855f0a4e243c46887a107f223024f4c68f0aca127c4f449ed919607242af879d113e27b4520c5651c9127b62af88cb0392038446685650a8e149c37289ed093a127c45549ed8dca1a3c3738de113d313a4745490f89ea15842958529206e3d041ba8d9903d22c4c7d683ac8d4704ac7584345868a0eaa246c13b21ee428a0e4c56501c20b5448782d51b6a0ac446685b501c215842af852713d21a3434781c905fa1b84435848d10c633b424f83f910e5123682b8853063e0f3c7178cbb093a41dc43941c98aca27a42da82b114820bfc0e48537093a1a3c2a38588839327b4466852d0abe0b544f4868f0a8e1594070849f0b0e105c35184fd091a0cd4676868d1c5e16ec3718d070a4e0724206868111f1072619a855f148607244604a438a5a149c20649ed8abe14b416a85650b761b8c683868113d9290616a8c9904c631c2507c7a111f127b6685890893d31b947704911869642ba466c8cb1199243e7548e06919b23342af888d0abe14b416a86e111d3342c47248cd8abe232c77086e70dca186c352862b0d1e233442d855f01c223a43f185650a02118c27486ad03c20dbc47ecdab01360eba474c0e10abe14bc29390270b8a0bc4131907b11dd23362af856501c2151c29390511c76127447784971d9a0674896828091973b8437185d704d522ae22e83f9185522a616b8e069023204423b48a586ea13d41d58fad1b31228e712834b1cda3bbc07f8d72913b111467c85d91da522562b790e0912716f42dd84c71e3d222e24d84b49113149c440c5cf0b85211e1ba8b5307562c4c7d683a690230c741d347f987860c7c22183ea87170c7c1c58eb28fef14b4293907908191fbe2968e6e8fbf15bc87147c98ae2435a3a2c4511b1917260fd85a8891f11241e78dd90b510f4622290ac84d7151c73241818ae2434a070c5610302151c070826b0fbe0bde8558e64856f0b5c15b8da91fc109ae0c0856104d60f4447682f70b910f46135856101c206042a383d111120b5c2768fe11ade1b444748cf119d2361c1a588d887a31594135856101c206042a385c5091e23a2135c561030221641e888e104d623b46da8e1b111109ae0c0856104d621621e8c561030203842a383d111da114c73486a687a315840c0826b81c2151c85a8def111106063a286d119e21b5c347826b0302159407083d10ac243843d08d870fd11e862a3852d1cb11d162a38e6501c109ae070854704d639922e2c2f1204e098c3f7426b830215941e885470dae1a3c839856101c20f440c0826b0dae1a3c86a85270b8a1d1470d88f48b8b151c2968d0d1f0a3da4433426b87a2060407085610a8e09ac7328537093a159429686d70d1e33b48698d811a1623d2135c0e103020f442b085c504d61e843728d868f43149c3a2c45507f117160c0856501c20f442b085470a5a3a947c28ecd0f92105c24e8f8b1a6106061e88181011639aa135c89303de21820c0c56103021d14070856104d6241c222808b05ce36ca135c7a10f3e))) (q (q (ReplayFast.packedGroup 6 0x296677846d08e2029430081cb036e1ac453a8cf982863b9253ac5410a560bbc0a682728d63029430084710d623f9c6778c8909b61504295826f1ef219741718a071413141c504465d88d6197441f4601814a03246448a75045e33bc2a080a50a660a5c6448a750c02409c4e98b2985c60b54456460181921504295814d04e618041774a7583b2279a052c4d10a1e136c5948fcf0a6613642a08ce919f20a5c14d8a750ef2019c0368d0f1f6a35741d780a51c820b3417f4d0f89b211b42379005075529d626c84d100de0d9c1b58a75073a3e3c08c801b01b602640ad4cf989b233a42358cf8965313642358b2919d233e624983aa965315042998297165205dc67785410a56053413982ef1e160bc4582808b01aa1f92594c4d10a1d26ee4dd89a503ea249a32ec8ad0cba2ca2677cc8908d611c42e289e699d313442864cbb88da11bc202834c993b134464e4c21893a1344610850a993b142c2358af8991312742688509185711ac57c8c2188da022c5fbc49f11e12e3e6fc8e06965f40c416646b18a661504236847105321ac47994b2985b226a209cc47108de04e223bd13708ed2c9e268852b0b552c56268852b029e16ca589c1cf1ac92c1604588f295f3022c47641398272368a541cfd1131d29d6299853f08ae1032521c46b08e2413a520c4d908d6134423783a3066127b620283aa93d3032484a490f89da3f82469c36b203d232e77685a884c3098415248a9960a2e3c0b28bf69113159c677484786ca0eaa408c0371fe51fde0f08daa8fc315c46f547bb81ae3a7a3d4c04920251e960638f528f43327c59483e119511e761ba83ac841713fc105451385ba078c2808512855313f40f184ef055116de2238dc08577113c1e28a831d8e0aec37184c70b6d1af66b68d5f0d791e5631085248f1b145c2d14785878215bc265477d878639823bcc46d08d612d23b5cd311bb23aca317c1e305ba144e31785130a2e3cba289cd570a2618ba364c4470b51082e6fe81a11bd2082a359c1db055517160ea819483a7028413a827103a63a222c2cb7302ca2be22b0c083004d157e2cd909e8a53078c85e44cd8a46146c28a82d7097b3cc488b90470b45129e0508037006a09ca24dc0a100ce00dc01a806520e9125659383e3193909ae43181ef112d072616b8d4a81c31b0c2eb88a88143222405040d59cca35ec6ce40a1839202842af88f3092a223c16e854701aa126c070826b11cd038607081c90abe02844798da71c0d09ae05081c901c2157c4798495111e0b7470386d11a2e09ac45c852d205e343a24ac54703920354050855f11e609ac45c80e105ce12543f284e51cca0b8c1f486d9011e3784408449b83c6078444787e505ce1256813885d091b399c828426b891a1b0c2eb826a891b0724050848d11be157c479852d04d61b4433f87450929123605081c901c2123424d426b8392157c050826b11e5126e71d88f0891b072405087790eee1e844f6856b10b9110616086d6872f1b5c3478e3a81431e74220839701aa072407090a91ce21b6436b8de10d1e0f3c0508e3b11a511061cb80d5039203842af852f11aa0f3c349867f0936110448685f5214204ac71c88ac888314b424683970abe072406a80e111aa0f3c6f086c919da240422085611f5a0ccc521444181c203540e4855f072e23541e78de10d9233b4480808b063e110422f81c90abe22b40a182d51941126e2af81c901c203541cb88d5079e37843648ced1202137c24d8d3d1219126e26b83970ac2157c0e480e101aa235404590cf079e1a4c33f831f0a5614a42fa869f214205bc456850f15fe07a48144397839214ac294808b205907ae3fb83ce81ab03841cb8547039207ac24d84bd0142093406a849d1d9a36f446f40d5888e129c252849d078634c447e86d70cde29d406a8ecd0f0912f6253849f094a093446987a90f4a23c406ac31f0786110c2728d31090e1b6436b8de10cbe19bc2c290351dc61fe41f280d5016e045470f449b81c2127c0e4849b0f3a242a24dc49b0f3a0e5c05081eb093a07240708ecd11fa23ea24dc1c90a5a125668588e68827137c1ce439783d60e5c24e81c90ac2151c29384f5092e12546c7850d03963eb404583a7018e08bc1718e650a6e1b5c36e885d07a31a3c2ed90b0872f038424f81c911e212740458d8e869315a4723426986f2098e27a839c841b22b40f7887683d7149c2af80e10392127424f8915092e23cc04585090a2213541d780fd8186084c86840a1839203842af820d111222e446a80a1110a139416b83971fc102860e4888907a2232445c820d110a07bc42a80e10abe235427287670ed6022c16b8fe10db21b5c6f0868f01421f6487682b68143038427285470a5e149c29b849d08ee41b40c4838901423c74131826921b21632050c537095e33a41b381b301fa03fc03b8349045a02840f5821c87a322240e4820d110a157c46a88b901c2283c09886d10cfe126a1cbcebd118508360e4855f0a4e083446a913d116d08360e4852d041a222445c848d215108360e48547072e22e41e8841311920f0c73286d90da2186c33f8eb10936171410687d887a30e5c0e484bd02560e5c0e488b901c20f4424dc1c90ece1dac45c852d0a4e429422888c3093627b47c444bd827623221cbc397039212f2247c2f70fa10e5e2a3904d05ea) (ReplayFast.packedGroup 6 0x282a08ec11d210902360a3892d010202342f681431302286c0528646811b285c05880b7129602344964081810203e60908287141502064da826112da04340de802d007e0a942ef80f9010224b405a80b3138233844cb4081806626d4130896d021a06f4016803f054a177c072853f0a82282c10689c1017202bc4cb894b008602040a089b8854b0d3c235846d05490986198826113810cc608e80f9020e0cc44da81bf007e00b42468a19022a177c1ae8a16891b13644f64331817a285a152cfeb06b5098608e908501f303e41448a0a837b06fc0e089c1037a287a07cc2790bfe25b408680cd01f228741f6846d08de0fcc1fb8a19228a2852106c1d7041a3bd44a5420d82e228720e6ca1908ae28820dec507144106e610a8f00811b1364268839d0cd9017e08980e880bb134429585b280b707340af8161127d0066045885c802f017c02d846b003221c402e88770372127400b82d11c0e1b646f0906d031202342a0852b0a0e1afc40486b104e506e602d846d003221d42358871093e02344f340198032017e04689ea8033022c00c822300ba005c168846b11e62e3c476401980b6017c0de801905fa005c0dc82e7106106f624e81bc839b258c0b5894083730174046846b08e209340dc8913033207320dcc1b9011a279c0decc21193906e624e85550919065601a847108de021406c80268033136c10d80191425017e0de801700be0b9c23587fb011a11c40cc81cd0f6d017e0de805d100211ac3fd85511bde1f3202ec08d13b2005c02d8e44803311b423881cf0371005e00b808d13a5005e046846b00be065400b805d00321c8c0788fcc832b017c16f871f05aa180440a405f8a5602342a0826f08d611c4106805f032908362a084db037a0834166805b08da14ac046826f1a3e0b543e68a431ba5083602d846d0a5602342a0826f1a3e09c425384db09a203646ae808504c2083415885b305fa0884400420d811a1504253852b04e203646ae805b08da09bc68f820c84c302342a084a70a5609c406c8d5d00b611b41378d1f05ae0836042805b09b640c43e682fd044107360c689a4837b081c046805b060227620cbc20d11e50236046805b1e963822090c46d08e20732049c92d12660f8448d408d811a30ac049808d0b8a016c268850b210a04840de846b08da2fdc47640938b8a016c09484d1012502362e2805b09a202340948093a10a1432046c05b01263bfc04640938b8a075c674408d8ffe171402d8197024209841528a07006a11c42358195011a01dc17187ae811b03b404680930661065e2e2847108d606543ff8a33148a287c4af83e10cba23cc16881968fff17142e88a448d2b223c571885c8cbb281c2a0852b04ea3be44af83e11059180626d8541165d1716236805b03b611ac77f84b48a731afc1cbd10b1ec9016e02d85d1072d0fa61b6829e872f2c9c02d429f83b21de20a3c1fb13e502964968391142d01864c681f31325016e0308b0500b63224522405b80c2016c052846b08da11c40ed8fbd096a0db40a3904f0a0e15042958d2108c1051e2688b050a1d01860528c8900c2051c0ed83b905c6282426881970a1d051e268814703ae14320a3c3b9028d0186030829f05a232240cb8a44853f32240a34061814a076c02d846b08da018416884b506da065c0a78460832f11ac236808b053d01860528c890a8211ac268846d08e214ac7de82750312413c287808b11da0fa4478405b814a11ac238805b032e0a840ca80a500b6065c1508c8909b211ac268846d00c20ee419884b506d60e841cb88ad11aa0b5449589f3071e27e21cbc2e3135224ac0fa8a09137d0cc649c89af03f6281a030c0a500b6065c64484d90a7e150423584d108da11bc295827500c20e5c04583a30872239c1988b051172111c6a18a3a872f11b429583971a8629121cbc46b08da0da47f58a4480c32904168846b08da01840458b05053f23b447883971c0d018626c84d1074228bc49d8a2100c206f651a8960832f029464481971f7a0bbc32e814785c6281a02dc0a51912016c037846b08da3c447f5893900da11ac2388195135e07ec1738a0680b70a7c02d80a5191211ac2369095037a08940a387fa837b11ac268846d08e2273449181db1626171425a836706d60db401580b31362268c1a789c31382271c01f81bd0a1e271418781170bbe022c1c78e2c828f13a440087ff05c6051a1f4c69520d90a7e299854105e20a7c77280a509b611ac757813b206238840cb871f0f561e7c3cb8767031a380a0a3c3971fc1016e02d8ee5204e051c0a180a51912136423584d108da267c490895103b612d41b5836d132e0e844cd899900c30e3c45c405b814a136c2a0805b059a04cc09b808d00c24254490899303ee2632030c133026e023405285410a5627a41f48ce900c2348a046c47108de018c4f0405b814a136c2a082e70a72050c167828907d2018c02d808c8a7302941738c891f7a267a046c5330a7e150429c852b029a023406083e9a12a0494674406188d611b401b903100c23faa052c0a50c0233bc5418c890a8211ac2958a7504e626ec047814907d1343e2b3903287d30b441778ee51a1e0fa44898ded10010fa668285550db20fa46f086bf0ff5343e41d883f0f6e15441f449bb99de18044dd4a7595061ac60a889ba8c0332244f3850713d5)) (q (ReplayFast.packedGroup 6 0x150e1cd808b0eed0e6e1d0839b0b82150c007800d027a0dfc2c685c580ca01a469e84288b1b3094394873d00ca003c080858d0eda17346858775077e152425c45c187420e6c04585428b1b15ec2e04543801e0034719813c87370e842e785430e7a1ad43948065001e3624082876d01ee0e6c5a6876e8a871ad403280691b1210a42c681ef0a851636032800f020a00d401c87250e7e106407b8b0b17020f8c5c54543806a00e43958419199a2ce41f18b3c8a771ccc0f7874889ef136c0f7874303721d2226dc72f03721cca21ec5370ee5104611e84a687430e8421e84110e52019403382ad05ea003c0808b6501ee3ad43b6443d80ce01941d08411055a00d401c8069011635a42bd8429163d10e636b8f0c882315f4122902705ea0194007806705ce0abc14c8eb502050e8603280670eee0e84772902721720b9c09d87ab01160abc8a1879687431ddc39a83a107a90fde39a877703de1d2a1fac54b0d210e8639a849b15c608fc3a543979c7e163219bc44304cf155c6eb40938b06028411e855e802b00541bf8d3d066e005413380e300ee024c081839706fe10e42a1801307560d3429b8f1d2006022c22c433781c601dc7108c250ece115419b8754872f11541bf843d0da604ac39f83a10f0206e43bf831f054a1c3c1cb8d028743112474243379a1a0052076c31f1a05024e61280e300ee00541bf877708aa34f43b6401581c601dc612801504ce03b4049833708a61ddc2298c250f56154c22283a11dca429c3a543a1827a07a47bc81430116117a19bc0e300ee099c00a90b9027a03b4049803500723094229874b0eee04c45dc8b0f07c62efa0dcc55d09ed024e612879708aa1dec04981b921721d020dcc2a503721c42152c2ed044106e66c0878b1be63d92049cc250f2e36043c584fd0ada1e442a481b901261d020dcc1e91ef20b442768d6e81db038c03b8c2505e203b40dc87410f2e11543bd8d810f1615b427e82a50f220b5c6ab86e30bae33f47108758854b160c2cb876f056a35b438886e51d761a3c71d87868443028411e90f0837303b4071807708a6309422887830b061ddc61282f10e9600cc01c81b90e3e0a2c1d387668373005c050823d1ec643c416882a481db0bc40718077184a14b429d85430a7e03b40dc874b0eee088438f90f105a20a942f38c530ecd0a9683787aa8443022c145902d0ecd06e6071807708a603b62968037007230943cb84550ef636043c58efd0f0e13c424240e38092010c1d840b386c644ba057c09902a9024e276891080b7139c7b84051815a14fc2a0805100b6258c0a5814101c6024c49f805b016225ba030c5650aa63c9c2c4405b80a202b4054805b029601844cc80b1128206e44ca406180a2016c056814b02a211ac238898d015e250404980ed033201844c4405b80a202b402d8141032a02b411082a480b70144056853f0a82038c049805b0a7e15040718051066e150426d814f059a024c2358471127a0e8482780b287430174049894f07c6053c4a48b150a8214ac690894304a2203416e882a866f02c40b5898280b7016c4ba42a5928202c44cc422180a202b4054853f0a82024c0718141054906564c680bd133102ce7e48944812700cc238846f032901460288093016e02b44cc8457145d024e299853f0822024c02880b700ba0c7426c84d1074225bc5118a2707ea289c02e8a2907260f74457409380a202ac05b805d08da11bc802896f129a289c5168a2b07e605b44c1812112b20f847dc4051926202c448c8051125e02b4490809308ae24ea049c05d063a24dc48e85330a7e11b4237893308220fcc802893902da247c09080931f71014648e85330a7e0cd40598937082a246c056892100ba14cc26c853f00a2115c2e18439126a005c1f188e880a30fdc02e830f009e014418e80931266108c19b8676816702b449080b3123204fc110891e81672474090891f02da24da056cfc5017602cc05680a9037228322b0c97302ce28fa15dc571046e0aea059c0b9016615840b389ca8ac3259c052897702c6272a046c0c30119123606785e4828f01140a340b3817202cc49144779d620bf221fc041007e26da1d2c1bb1aca2682056c0bb01590d3e26c83ac80bb017426c846b1f5a0eaa198c24d1a7d0a960468994853f134414f850e84ef13a416e86de84c3043484b422182de24da106c4e50aa235ba0e6c55109ca11da07cc11b1dad029602280db01f102061b28cba80bb01744cb80811302058c50e408180ba265c04089570242252c0b48a1c80bb286c040895709b214fc26d854109a2052c09f814d087e0e944c089f300ba0b3405281bd143a10b416b887c837b231c0988882832b010c750414781ae3572090c043032903e6238846f00661582074c1cb04263592040c08113b9023610a8e40810302344e08081132e0c0c07489f3125a1364268839d029219b44c081611295020604689c1010217dc074892d0282260450d8f15039903a6235847103ea3cb44d5408d81d224b407c8997148602344d540f98242252c505820d02c225b4825898081d304844a580e9029226040a78161132d03a6238846b209e26ac09081d701f202042fb80e509b6150429589f304ea09440a380831302033c0748113021a265c4b689e904ee08820a3c4d909a20e7460f405f819e017a090c1d71dea) (ReplayFast.packedGroup 6 0xe43d385670eee162404586c318fe2c8c2eb83e30b49004601b80390555003e0338065055e0044170800f1c0e1b646f08013093a1afa009c00f006e00e42e78c94801f00dc01c800f0556003c01980390b9e363c63f8a8f0eb60e4c647400f80ce01a42e78521001e39ac25a400f806a2c8c01c8c7f00ca003c0098069030210a41a68c8b07c2040c5b6876c8023019c03282af044200540078011006e00e438082e90f3613c40c08483090a06dc3d1849d0a4e14bc6d684db0536148408142e984420054380806700ca0abc13b42a58d1e153c7bd4277802a00dc112818d1bca2fea105cc3514fe07ec5ff41b5802a00440338db71a7206d4143841083cb079410542698ab23ae20dcc391188901861288a8080b3018402c81b90aca088438c83f705a21b1a110c0151bca44720dcd0f900c301841fb8059002a1c041768061802a1bb416f801500b21c040dc86fb0072018437a85d119420c7c6ad86f280c3005402c870105d6005411086f480b309a42758061002a0164152870d0dea0b942b290ea80b309a41c38061001a0a7400a86f50ee209dc39e400d80b2003c006801313c90ab62b2858a854b1554386426980c238843a8418189e20e82030c0610aa600540c086ef0aca438437286e30d1e175c1528d31141e1c9c1bc872c8443005437882b50dd906060c0822105a239fc3688cf10aca438413441818302005437682e104d315942a98015006600e41d386f309d634c436b868f0b123a0c24e86f71d9a35bc37e41819cfe1b4467890f480c306040338015002209e40da85710aa600dc01c82ad05d209a4379844909d601846b88f27093a1bf474184831d3a0e6c3bf43a1806e00e47d9439b802a23f40f591310ded0ba600a84f509e21bcc37d88fd03d61bdc24e849f1d3a1bf2156c5530a021f220c0c5710aa600540c090f30df1093e18f8449049d09866e385bc849f3a646ec8d02805300f413040158736093c2a48029002a0ab43948db50e7a126c3868d0505ca06341199102855b005421e8028802b0e6c033806500c601a415680150aca3aa417442ad8052093c15683a10e4a441c36c83d71c421c9a1ebcde111fa07ac717872b093a3b3439843a1855a00a412780330072126c383818d0ed60e9c39342ad849e0b8c1564379806600e41bc8fd2855b00a4127839b1c0e1b5c34785910aca118c1d085490b1238ec2c58e83093a0f5c35d8231055a129c38a8ecd0e1d0ab6032806705590f5e03280350072019c1ec83d7055a2c721d0cd0505ca08cc86542e9849e13b42a485a305a2409c11085fe80530e6c127854900ca018c03380691cca1b446788029002a3b82155c4f1090500a61cd824f0a92399436e85db0dae1a3c31582e309da15941038029054a41447c883071ade0c241b08117038e08a425482390cfa00f402b42a5806e00e439784f120e2120a14ec2e707ed093e14e824f1c421d8214ec24f053a0a94830824f053a019c03282a5049a0abc0c6803705560b7c60042ab806a00dc01c8c03162230141f182eb0e790a9615283f71c421c2a152c54b07361594032806300ce01a4155870b05d21ce46da8727002a16ec372868f0b1238ec15242ab89f6380214ec1b9049e1d6c155829d0e250aae0dc839b0ee215342c88065006a00e4033824d056a0b7c157874305d6274462f8b19204e0f841ed90b70e5d0a9624e85370eb9093e12782ab054a06e41cd806500c6019c03483e70aca13dc1d090e90f110f9e15582a5063e019c03282ad0072174463f42ab854a06e41cd8065006600dc01c80670ee21ca46da873d09361c34155818d14d2300c1c98c04854b0f9c152443d8a960e6c2b2806700ca018c03480150b761b9434785891c76127421e42a583721dc485c82a50e7a418438643e7854a019c032806300d200540328067055e3234019803907ce0f8c33b8a9e87cf00d40198039166e0e4c527424f80ca018c01a803900ce01a43ba8647002a093c1f383dd07be2cda1f3c03500722cec1f08cce849f019c032806300d2191c00a85950eea15341c3839b0b220164007800d002617143c883c30d3e110c25d86830f3619bc1f389e51afe1c643d1824f1a5d171632e806700ca018c0348647002a00e42e28691872619de1c88cc88b8b1974033806500c601a432380150b2a07ec66f84290b8a34ec26c8cad01260bba32ec06700ca018c0348647002a00cc01c8a9f00ce019403180690c8e00543ba8035006619741f18a4e8cbb00cc55346478eea15341cd85650b22019401a80330072019c399853b09361c641558647150a292c49283db07c23e52323c7750a76126c0338065055600d401c8069163e10a43238c7b088634ec3c8464787260e3c64145958eea019401a80370072019c2ca853b09360aac5888c0307c630122cac7750c8e019c032806300d2005401b85948c8f00d401980370072292453783e314e117fe68285a305ba1c2224dc23f093517de0c690ee8b833b941228d810366160436a4595983a00dc01c8393183116360b7816b16b1150e56c816d15610fde1109068874307a42ca439b80ca018c033806907420e6c1fb80150a8616342e082ed0f561ddc67284490bcf38843b345c18a86019c032839b0eee0abc01a8039164631fc1f18c8e8b1b150c1d0839b07ee1d2c110871f05a6019403382af18d1))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa3ffc8c5063e240a3d5c3751e8a2d4a197c32f07451e2e1d884050f0d0cbe1bb832e8ee32b5c3d58b8d02ca2c0a38fc30f06a20cea2c6c357076d150e2c685430e3e059c3b847878f0e1e2c58343f58ace0fd22c6c12b0b191d5627287548ff703247bf43cb85ce0f2a3fcc55511951a0e2cd86828f932de45df816d19851ede0b48afa8f5f2b845af47ab82ce05a455d47a986d2407a3d3c4d9075d1e8e53081f517951e7e5b48aef02e23232398c4df030e1652348c69119ae2a9c1c78cce87330c7402e8217073106de39881b68f372a1c1c8839318ed1a463488a9f071a2a8a3becfa71ca60a5a398c77d0e6102c682a8300815702c40558aa28f2f0904137479185ca0b64441478d871a0e4454b47838f1a1e0c0b1816716911e365cd8b5702da2fd23c5c16902ce2afa3c4ce4102a91e1e5ad8bf902e22b6a3c2c0b5016e31423bec391071a298a2c2c58517c51d860598fed07591d263b08bf28e671ccc3be81610e911df6564815f15711d463a88c2e8ee72b4c3b9816102be2ada399cb5515aa05ac5cc42218efa1ccc1108e0c8f072f240af8b8c8107020c04c478189a213641ce477f80ea1dfa037c06f00d610a23bfc07108511df63998b488ef70764395448d822612323bac01d0ee91dde2ca83aa8c4f007c313437d87620d941be4775804204f2209c4d708251dce563816516891dc60b48aae86fb0ebc1d8837d06991dbe0af816717811db65b5816316811d9e1ab83248e57010c3954761960205945c4475d83a2075c06a475b82fa05fc03b475982da316a3aace070aa23c8a3a8cc6906062f7a3a5c04906c601da3a4c165168d011e0238677004e060c13a474389ea3662102c38d040907e612281f8872f152417083971fc116362a1858d02be058c55e45438e8616342a1474395822cfc0b88b9c899313243a18aa9071a2a823a1c38f07223342264cccb154a0e4c66d420b841629cc26442b385ba078c276878d05651d06050846d0b023d9a15dc13105751cfe27685128e7b0e341ab80b7076a1994331864d0bda34ac7f747398036029a39ac68f19fd16360b0858c8e6703cc706815f02ca2b2a398cbeb07262992397ca8d071e3212396cc15153207d461c472b818601da23ec47d1edd1ca6646839119091c9e05983aa8e4b06140cc47238aae156c41d44798aae11e2311c62304d100e64168039111d019e128806684fb15c413e471f96960594566471989fa37ea38ac56519fd1c4e6bb8b7c8e232e447898c928e1f071c33d470d88a63692385c5d11f2d1ae607b86b90c523b52384c54b05811c1e18f8dc31d651c162c9907c8e03156c11a87848dfb07540ed80d489831314260910c8df7011c0c183848df308f413746f783a209ba37acb531f964302379c3710b6e111c7c646f181de03520d5c1ab095e437a36ac58120c61b52377c593218512ee17384ba8c47188c6f08d028ddb0b8416b880a828f044408a8b0c801b00340a34601801a180209cc00d02711b7e00687a88dab003445146bf801a36e235dc00d19d51ac600691008d5f00346bc4699801a44620fcc00d03f10f2e00683ca8d0700348244385801a0e1233ec00d1ac119de00690388cbb00346e24647801a3fa22ffc00d1d4d179e0068e188b8b003470b45c1801a1aba2cac00d1ae5158e0068d148a77003469444fb801a3492013c00d004d01de0068076837313ec0dc8c4f071e311a0dcc393037113ee53e8a7b071a29e227bc38f14b1136e11287d089932a540fa8c128977003430083e6894f164c3be427f8ad609fa1bcc4dd06f1126e2ab87f8890b139c34c438b89ce0e2a157c2d9055d11d62738ae8887b0284691441185c6243a1fbc2f10b810f9e0508e7487b702847af426f814209ba13ac0a104e909c6050827087af02842b143a18142420a1cdc4f522350de626b8e4285e7382469642e98142348215bc23522650abe2ac8fba855713c4822429d8a9e3daa13bc00d06da07646e74273871e2972110c161157506de5338bf1071e2fb20dac1170b15060652a839116fd054e6c78e2303b20dd41d5902d06ce1de2080cd8f1c46076427a837521820e74063831d00ba360c11740d5814209ca034c289054d019e23a83e1104d0196091900a8073418447640378992187201ac53717ed00ce1198268802b028412182748027050c08d80db020203e47d08085204e343409e400f85e207a410d400d802600cc00a80350de20b5c006800f0a9200dc37d8e070dae1b443478d171c761bf40f182b30a3a162424e85cf036900de0078037007213c479f406385c601662768df91fc100d6112801305c613b401a8df90b4500d62a48012801b003c02c80150e0a018c1c38225006a00343cf406380b2179a01ac05900661d2c00982d7171d00ce14e800e8027003c0508035006e37c411080130a761dd2009c22100b21eac008c5cf1e8d003e00780150dda004438482210e32152401a803305de13b406a82b702ee054a008c221001e1c642a4801100b21c7c00986d70d1e414417987068027003c1108e650e31004624e8011001e088417187188023003c00a86ed00221c4c1108719044a2e3a007c059002a0194031806700d20abc00787050026127400882771b95004e11080590f560b842aa81b70f3e060400941b780b2005413b87048027016411087ab006a) (q (ReplayFast.packedGroup 6 0xfd60008f9a87e3000420443e980023d6a1e5c0011a250e960008dde81130004044435b800213821a8c0010a890836470820d11c50d3e84d888e832b135c2844185830a0652190c08b0d290a7e2c4870f0b1506f62b384a30b110656480845112190616229911e827314dc22e41218116237a033c94100ce1dbc4af40e98aca1622070c565088101c61ab8070815b0b4c4cd40a58a021bca040c0e30eed01e6297818480cf058c4a1405d85a62462028c5650805010e2a4889c802f02841e5400d89861302004c5570e0d0006071800909a2003400080510272002402e84d10a56005c021806707ba0654499814d027e0e4c2d986010101019e028891b1355010e24e800902fa1504235846d08e2052c0a7819519d2413c1748d9f1f9a20a424f8826802f000402e801714660f7402189390726019c29585aa8087000402e801714660f740048b1500ce0e3451640178002014409c800900ba14ac2d58043123601e40a6813f0c02005c1ee8081930a27f40de82d7088a21f203cc0010a5616ac021891b032a019e02885330a7e11ac23688b5116622dc2b3854b1a1e205c25d887901c21622021c00100a2002409c852b0b5601740a58141029e06543008017071a00240a0814b08da11bc4c78a2712b2260c7ec83ed200a288c1f88a2a802f21e445b88b105ae04c44be400180860144004805d14620d640008a3b19d2019c49a8017027e261c03e8a2900e30e3c05b900f1ff9019e004814f00ce2802000c05d14620d640048a2900e224d41c780b7077a1994331864d0bda0002038c46d00ba28c41ac800908de052c0a0895d130e0f84067866907da401451283f1146d014602e831d0f01003622b800d0a11010e00484571479005e518805d12ba0f844d5838f14510036004845706da0a7a000c0011ffa257403e813f130d0026021852b0b56116c02e8031063a1344236846f12e200241ad8fc3228a0d94040842700a21e9c006899912c60e341da803d0a1a290c116866501860e942f1865d12d1003602e831d0f021e9c028803109a215842868a43045a03a40619121074a259432e891b12d23a6c515816712dd00264b8805d08b600c426c846b08da0fa41b680ad1fd61de40dd81cf001226644c58357069e00fc33285e312d202041d5400988b611b423584d107d2143c1b68779039e06ec2e780171fd602b44b8805d063a1e0420b803100120cd4040896912ca1e9c336891b001a0f8c4a9812112f2057c2c6896e801b11ac23688b3116a13f41fa400988b60db43bc81cf037601c4236846b09a20fa428785cf002e3fac4b8843f06a214fc056805d0a6610a420a8a8300120f8c4a98151001a246c03c89df00ba0ef433185ed1ffa249a004ca8300ba0c743c085330a7e11ac236800902a234fc48d84bb116e22cc45a88790ace15242748814801302b402e803112b6254c02b85e5091a193c00489790642029448d497188b6267451b8fc30102059c4b849ab88d611b47df434f871a0ef2021c04300920d3a033c05d0a8211ac238904f02960ba44d6806712b906560ca805c86a301741a883571445256e0898952832b0f741f1895a815b02b40ca47ff8ffe238a4d4c2e31ab1263e02e835706b2289a0eac1d504dd259601f803d12c90a6e0e7829a92d3263c0878968934b3ddc4d243ef87de22323b9c3530672397c1dd473384421dcc1c68732934b14447a6850e925f24bc46a49a38aca3dd42c544038ad6100a4d0cc17187a07d454d499fa07e143a43ac02d0056292a201c56710e90ffe20183fe923b15c46ea8d748e4b022c41641858e4a061448e419383aa064a3dec7e30f7a07bc3e5457586ba19ea24bc57509fe125a4cdc565046a3df47a149979b3633cc870486991c607bc43446ab8a9e3e422c8c5910a02078435549958116239a379d0e11a82353a316c12b0de5125e0d082330c590d1e04587e4836316048878497068e06c24c9c22503c207fa4c6c08b117126266da88568b5713cc2e885aa930309ac46e4977847a0352393d0870e4d0d0e2568342897f15242c341c98a92072225ccdb5100d0fbe6da885a839308dc0e484b9097e0fbc314827e8db7176436d8eda92eb32ac5b983f3196525ce27685a288f3062423c43438686443a4b6c5d70821259e0f4822e92c329ac1c78c0c89ab1354284495792ae30c24a0c94117cd257e4a18b94926324c46ee4061949a01845354957981607d45484951896612c403b494f8a76406a4a6cafd178205ac5bd45b189e616c24a5c36106ba33624a4c23d04e125064a0876f8ede2d0a4a2c4d70a19250e0b68b509283057c5bd47a195fa2dec0b28be6892b12543d0493f8a92416a24ac49507ba0f7c592493d966232da49dc5310a7a0a6249bc0a11ecd24c62a985510aaa209a439c1ef10e524be4418db510a524b62a48ece925715947ae8588924b152c2c4481f893e207a491c2d5111918be276862e8633079c18c492189aa143a120c2411c45247e4368ae31141247627c8fa2923701741c9838d12610a7e268829f0a1124662b28235225233ea488c1291b3d243e5c690891791240e2768e4e91fb0db428648cb97ca2de40af8bbe91470db4288489d8a9e1534415481589fa2442120d02b075906c60d88026845b08ac116807683e3090412181f10d5d1b3e367889d0dc613146d8480d88f6) (ReplayFast.packedGroup 6 0x8947ef870110ad15ae17581b191ca0046290801111ad03d607a81b1041b44d447240f585a20bac17388e5104a155427680f507ee238c6b788e700223ad446b40f585d62394173882510ae155400884110dae1884315868f20a21aac1b0855501e906c681381b1104a167c15382e120ce239a0d8d02710ae15ac00888d7216a239c31d88e108220b8c36b820d20ca1c22008c0110c8a239a008c0110a92215c0e4888703620bdc3ee41b190ae03dc1f682f50b9e06c215bc23505a61e5415b470185c21554383870111c213b46b790e711c51c1e46b86458c8a361a380c4731c0e08343688cf11b0e235c022c1cf008918ee42b857109da0b8c31d86f38a92435a31dc4fd11c6439c474893e835312bc0d48e9c87cf18ec02b41cf8696073a071c0e307cd0d1607183448a67038c29946db81c625420f8c0e303e108b6071822c8dab038c39846cd81c61d6a13bc0e304ed1aee07186ba8d63038c35846bf81c63fda220c0e308811a66071869883f3038c0fc401781c6005a341c0e30d050e1607183848cfb038c33e467781c619da32ec0e30cb91ae60718fe28d5f038c6cb464781c6191a2ffc0e30bfd179e07185e68b83038c2e0459581c616522b1c0e30ac5009e071802680ef038c03b469582ce2b42344c417081d19164b686e289b3315c3b6816702be2eb20e7c57f1ad6343476684d920c6073c1b68e15084e01dc44083b10756234c05180bf018644744909009060231bc1808c7118d61e344c68453118e152417b87d289b315fc8318eef0daa0f343bb4045808a1362316c4ab1a7117e61838d7b19f917c624e8688880f165c0a944018e8a111c36d43f586fe102c236850e87d3361c37185d71fc10ed60b68b6e873f2e940b68b6286c72f7c5d88163192508161f484071d21041606d8e8081af035c0828ff504090d461328fa6852313541d5403f807e38da083d04b0ea101a61b18b61020e01a462a8115162e035c322406998860d8c5b0829100d23c4c617406986c62d844e7840708020d440508069185d081620083f4820f18b41cf8c5506c62d840838405040a2e8c00983b0840b0d8c5b0839f18aa041c2028c4d080210942038c5118b2273c621829106a2028469f8b17040a312c70a901e820f0e7c62a836316c2047c0838c43051230ba1d4c82f08aa20e21cfc41708b10d8e316869506c604fc58b436398b231441b18ae50d72043406685f086c71ae4628814114fe04fc3c28b17021a03341b18c4d06a63164075c391076a17e4075436382820ea43578c4b06c60e7c7ff46b98d5e312c09f8b1718b20f7c62a83690282407c1ba839f1c291abe09f8b1718a2050453f873d18b117c635785f120311abe0a08a7e8d2b1d645d1462d8c5a2f52326cf51041518b63168b6102ce316a322cc43204630ba316cc2f1886412c5d1816318b5180630088e108922412300c4471b9113ee0ed84fa8bcb20c440445cd893e099a2d6c5cb0b5916c611082bf17c1016622880588aef15dc35c45ab92c2303a2cfc8250b66215a2b0c2cf02863de2292c0c71efd136e1ef842287d30fa46a444cf97a22b7c0b28b5c836b06d4184441d88aa3a0c77d8ee0883715947b28e7b19fd07fe276897320a607fa022c0451c1d0b2e68c841083631c4c7744049a21e01240d840b181620b2a1e3c3c707f30bac89a43c7899e123c1e382710ba216ac40b8e290a4e207422a8ee107f21b9440f90c887f33b841fc86e4878f09c42b782d3046a3df431e85250d1e1884380875300ba153c67f80ad1bea107420d84cb060e095c05c81c5078e1792267c27108aa15bc77086e50d1e133c247880a899f12ec67d448f814216aa138c05911821744138805911820bac2d8427180b2230443d85af103238a483088bc80b3123c43d82d709da123c43d82711186167c02c8fe10dae1b4436e862b1a2e176c2678c25109d123e13888c309b6158417a848e8ac309c446185cf0d6e158463a82e7054d09c6138887b05ae09c443d86e1117609c443d8a8b0fda22ba138c2e304e116361b0829e84e315942a4827109da435c6b78501117e0fdc3e84271909e1634138887a8b1b213c2d988190ae216322d9c5551cca15c436b86d10dba18ac67885db1daa1a9c0b38eac8b1b1d5c35f88af21a622ea138c4db20b9042608480dd04e1136e2a988ae80b3136c460887b05ae01622b0c5610b1a0b5443d82e311823afc32288ae8b1b16d464d808b115d158640c856119ce0a9a2b0cc5d05c223042e68c748abf153c4d1455b9cd2361a1bcc4d71e82366404b8fad06f1155e1b684d5108d15166638be902ce2df2297c52f052d15063ec882320be233a0f7c86b03de227a29fc0a11e3509c63dd8f8704e114ce27889510a110d162ca8345004d03d6170823304ae134407a86688a570b8440d41af879a06bc04044e1917607ac47a44d99cda3e141a58eef079a16521f3c2e707cd13462b58ed487cf028411f83e70bfe0efc31644c39312221a006c55b04660f0c006831a898321e4571884c897721e420c887a8003000484843ff80020ffa251c0011b410c66000831884830004120448d800224da0f8c00103e111c600087aa88df000436640938002024a236c001205511ae000855e88830004357443f8002360a20ac001205110260008d268807000481b43e780020f9a12ec00104b9))) (q (ReplayFast.packedGroup 6 0x11cc2228e990db21b5c30a86210a823c5c42a85370e9900d6015849d0572156413383f911e6063417284471d321b6436b86150c42417c78b87e5006a2172133c2b90ab2093c0c680ed05be11d41c5869b0d3a04ac04786710c2e189424d905f1e2e039413388011dca21da133c2eb02b507362288672824b073c7c2402b857200ac019812511e6111c2fb4125805611cc02dc3f9007100ae01582b90ab2016c46a844509ca049417085a90dae1fe4347851d19fd049615c88d5088a13941cb83e10399016e27985d1218e14e4442402b85720f3c34d8671090a110c1e18559086a1a3436b826706e2016c1ae8417016e00ac0928e9903161eb46ed418b8ba21162092c31f05720f3c349867f031606ec239819b0e4e378c5e68c03024a306a15cc473104620b41b884430e460f0c15c8485079e099c02d80b70d261a6c1ae867f0ce217d424d8435188217ec32b83ba857320b441182b90db2127421942b9893a20b42738443063e0dc46f0865f1d660e540e2835f105a0c7c273865f1dc60dc42218395016e378475984730e461c743908ddb057220fc21a866f0dae172221ac3c308860c7c24d811507c910ce15c8a0f107d0ae62e884f30a110abe1e181e3046a0abc15c86350c6e37842ec8d0307c610d21dfc3cb0b060efc79085fe88370dd421f43a988a60ea21e4c54d0a9e152c41343c18a6a342a14ec29d0f8a1f041e085b5011638ca1e0c3c90f990b066a98ee0853b1f0414e82c10f860f043e687df091e1f2a1e0c7c10b6a022c2a6829d05821f0c2d78ed90f950a763e082c10f863a0c36083c901161f3414e8e6b08b90a7616087c30792022c1e087c5078a164c3e687b108ca0a747a387b887830f243e687b105821f0c31f87cb0b1e1f041e0808b1d0639ac360845d08ca220414e857d0f710f2616087c3083a1f02160c2c10f960f1e279911d0ba214240ec8e2908b20bb60e78fb685830bb43e383c707da342c3e287c1141e1b646f082c1114a1efa176c3c705da342c3e242ed8a421f34873845d05da1efc2758549088e35c2176c5210f9a159482b82ec878f14843e6856507920bb63e090d30f890b0671785f103d50ac614386f885573adc21983710065091e123864683cb30a40ac41a98352056a0e4c3d510d906c62c1848c835305f407841a182f20c32019c1a110f206c42e781a90f9e00cc45a822505aa07947a3884c834306c42e78033116a06a43e784ff0d6e21340d0822503c2353c24b8619102e175c7cb8411116d06c601981a90f9e22e40d888b509fe15b437988b6836306a43e788b9036243e440b41b1855622e20d4c1a9036222dc1e381a9115e0ac403183c50b2606c445b81c9102e00cc45a846508362134119854f0aed0ac60d888b7056218fc45c41b18392205c0d488af0362213476e896d0c5106c60e488170aaa0b8401988b5035222bc2b98c25117213f40d888791a9a018c22784ed1f2507261608879036222e461282c110f20bb445b81a9039222ba176c0a103520bb21e3c3c71171106e2e586b485db0f1c87d88b885830ac485a88b8856306a415841c9839221320d4c1a910f206c417641a9806622d40d490b511721c2c45b8549036713f42b390d683530bb440b8033116a06a442685b3116e13cc2a788cd1ada127c37288b30aba0b7c42541a9806622d41f6856d0e9e1d4c0d8854f10f235b481386e50dd60b4434785db19fe06d41848307094205ec14f403383660b0445c81b110f2106c3e783f7058222e420d87cf006606a42bf8817109a0a9c2d988b7222a22cc40b85b3116e066c0c685d11811106e16088b90aca00cc40b90e10dca1a3c8328cfe85831484019c2b11172205c019841b116618443e783f7058214e443c441b895613c431691391f4e3122019c2b1117215e44578817109a0b7c76e86290bae187c2088033116e445445942b1915e0f1c32288b6836706cc45b84f3056216b445c42b1836622dc155c1b10e1621e20d9c2ab10f206cc0d888b8836714840d942ab814206cc2bf82ab11660ac4176c52111710ac62bf80a1047e11ac031856508a616ec8328e04836722bc0d98645117106ce2bc888083630ac42da84c103660bb424e84c3116a14dc20d87cf116e144c27281b0898706cc176849f036306c4459441b83660bb424e8ecd078d06ce2b285b5056213043728d6d21c222d43e781b305ae36041e388b685db15940d8870911650b0624e849f0a6e22d20d9c5b50562130431986e5112635b445a81b31ad6115445742b38aca0b020d8c2b10b6a0acc37181b105da22da0d8c2b10b6a0b5c2668d6d116a06c415585470142205c11a856509950ace68385d708360acc45b441b891e3d9440b42ed85da35b445a42eda22a06c62c084c081eb0b740f181fe80c706c4473820d11ca13b400882d100c6221c2a4873f0b461f743688cf101e906c60d8820d80220bb4412820d00c6221c830908111c10836473801105da209403188870aca41842a7841b056e3b044704011841a018c44384c310ae0044473873f0c5e1f7427e88e31b021c1a261c0631f5e221a07ac06309863b846b688e31b0223a2031c0f50fba15ac031859f104a18ec68d861111c118ee031859f104a03d43ee85cb21f2239a2cfc70b00c7239407a87dd044a018a2b5c0f50fba15ac473850105a20bac17388e5104a) (q (ReplayFast.packedGroup 6 0xcc6b384eb0a2a146c75540c585de26a400340a98b6a0ea2048c59b07e901fe08a84da80f70b5c449405f8a9e3c5a02bc54b111101562e7845e80a7244c01a890c809f09dc22c404d8a4e14ba025cb7d178605b4663404199320ed45d9403189e211b476540298cee0352003c041000e25d40148041009600c4655404b808232ac0038b7300522cac066866906ba329a018c031165501060208be3000e2dcc0b38cb28083001c5b9802916560434016803d024e329c6598cb1218a05b40608bb719363e840a0808d04322a540348c23016e0e440df83b706a60d7c6518cb51022082a014c007196601040148b728083001c5b98be30082001c06c81450b0a326c046864d18d101060af8bb6800f001c5f18cb321b6058c64d8bb7011a041a008c3912021001e22c8cb11966001c07c8bb7085a046c7c7811901be2cac21d801107c6402c6504007994e046c1f68425080a328c1a98c690b8201a405e8007018a1ae429d81db184632d424583bb1cbe0cf2003ccb1000e2a52018c3df196100a609f816d176d008e011806308922422011c443088e23ba00ac1c7017200a2002c00500622642002c01512f60014025896a802b00544f8802313f60da4002896b122e280c0b8894713de3e8410b82f3203e0c4c70a4023800a25ac018899100460334069807f12a9008e4fb803113220104027897b009a25540118141125227fc05b835d07be03aa027c04d12aa0d7406b404d800a25ac09f897b009705b45014041800a25ac1f98a02802b27dc2318467002a012c191838d13fd00c6002896b02ce280a00ac04b002a26443278031000a25ac01e802302be05944bd894713de02344de80b900ae06fc0e381c313a226cc50289a703060a1c10c8e4a802b19240188041009a27ec1f0801512a90136025864f0c9200c4002896b007a008c2348467009e02a406480c1018a015c4de8947125201340e1807b136627444d385d306a203344aa404f93ee049c02586490ca200c4002896b009e27d47f88a02809f193c002896b007a008c1b286df0376015c05e89bd0cba2742025c35713ed010632785fd000a25ac0208f3d12a901063248031002b00144b5803d08d2119c0a5813f125225ec03e80d30ba50016029809100a6017c082897b019e00144f8802308ca3bc41f680150ca61c7c4fa840513f60f847a4804e802b00144f8860700960f8c4ff400580a61eec4fb8055137a1194231805f02363bc474080150cce001450281c706be12a2002c91700090056029805f1d023bc408d87bb122e0104502800593a20f34359801504ba15fc00240418bf6014c02f8ef1019625ec3dd8955005a01544de89f7017a071c02089fb1e2a27fa02fc0cb12f6014c3dd89551322036c2fd805f049a0a9c4e840db93ee014c233865501b63a441f684051ff227d206dc9f713f60d7406580530f76036c1f68f8713a1036e4fd895512f6035e7ec89fe8197014c71e89d081231eec4aa405593a20474029c9d1051227ba027c35908ce118c1f08324808310144fa80410046013c1aa900c809f119c23283ed080a27d41aa833a809b06fc0e089bd04ee2812025c46708c61d9c4fb402388d2119402980231322044c087895513a225ac0258279051a34fc4d98f3700a9012e0118991021e25ac089895513a2045c4fd810b122e035a011c023009604144b5810d027e2552025c9d112f6012c4aa810d12d604544fd8023122e01340508204809b008c153404b8046013c026804b08d2119c0a589ff125201f43dd896b01a6174c2f5809080ab11a423180548047013c029846908ca09e401189fb022a04444aa896b13a204fc146897b1366069c30485ed01950156126826500a9032e0a589ff125201f4048c091072227da011c279009a012c029846908ce1194011896b021a255406d89b3034e182409f80ca81b7274414389ee819725ec069800b00fa052c494407f827e25ea02ac18f134d008e13c804d0096014c234846708ca008c4a380550196036c4bd807f00162744304828d034e26ca02ac27900aa014c234846708ca3e3c79d83ed13ea0cec32c860b034e0692011c05500a6119c23280c100463e3c79d83ed13ea0cec32c860b03be06964d9828d13a1008e02a8053021611a42338465004603fc39c820713a20a3414789b3034a1834325833913ea0d9427d894e83bf11a423281a5034e081c13c80a7003635220c6c2132079062e4a6818b02de05b455a418b958a05c45a140e7893a407202dc2c1082100ae01588ec8073122c140403785c233fc71f8cfc806b11cc004802b09ea0dd47a08d991f5a0eb47e5808b09ea0dd41d6850f1b1e090407e822b06d614c4445402b88e600ac01a888f105a0b6c27282350ab204c47274035905a00241fc88f305ca06342ac8035093a41b434686d712e500d61fc88f305ca06342ce85590cc2100c11181df03fd00ae02d88f2801300ac15c855908e600d401c80090ed21d9444284e9031a08d416c81e3094a080c70988ab038e062c073803704b1080e16c8235031a156485986128317078c16c818d09d2178c2f7818b0bba080a0c5c09105b201f41b982ae801311cc01a803907860ae418f8443031a093c004841703162ca445682350c4500d601a82b904ce235417588b907aa215481386110fb1099e15c82df031a22e4015849d0ab2) (ReplayFast.packedGroup 6 0x72441c80a1073e1524208856701ea1b5c0c4868f1c761624073890685c30e7c2a482551142078c1cf84ed05ae072441c80a112e61b6430a8481171e241a12ac39f05c6072441c82e704a909a60f5806284ab265400341c98a5e1b4468b81c91eca22820e4c39f05c214bc36b862104aa21b411982690391095629786d70c421b6430a82550fea417c0e4c1c9120d095681383f712160b9c41c851d073e0b4412a86210872018a28ec39f1a1e241a12ad02705ce20e40e4c39f05c213c420886dd0bb609540e4851d13c5072612681c900c51476278843f1dca0e24099859484ab0e7c20886d70d1e0b842aa818904aa147467f849d132a1422297cd05073d144e119825689ef2e1c27b8b8289f717cc1af865a89e7091416444e782e21a521fcc2fd08de0c0206bc2d505c60fe2015c02b01ad13960158dd080a700ac02940238056008a270c02b0c0107be01581ee830b00ac0c244db805624ba267c02b0f7913360158980898700ac58244b9805612e20cbc02b032d010e0158042898300ac3c844b580562ca2135c02b04d512a60159122894b00ac79544a180562f3a24dc02b1c21125e0158716891f00ac38d448d80561bfa23ac02b0f2511ae015878e88d300ac489446780561c0a227c02b0ec511260158848887b00ac435443b8056218a21ac02b0fe510ce01587fc880f00ac3da440580561faa1fcc02b112d0fd6015881287df00ac44f43e3805623e21f0c02b12110f5e01588f2879f00ac3f143c9805621da1e3c02b10010efe0158900876f00ac45643b5805624521d4c02b11a90e7e015890c85df00ac17743978056201a1cac02b107d0e2e015883686e700ac41e435980561f5a1abc02b118d0d56015885286a700ac41043518056220a1a5c02b11a10d0e015875e867b00ac482433b8056216a19cc02b11d50ca601588ee864b00ac46e4323805620aa18fc02b11190c4e01583d6860b0c141898cb907be2cb2189c3e107ba2cca182c93d197d0bce17e895685d700ac4d442e59e2604644a440eb81d62c820e0c1c1099d09ce2d890be835f2f1c1398bc4824b04946b5834b035d0836015820c818b00ac06242db805621cc22e42d992ae0b6453b81f314d90b660fd81f717f90b062b88ed4857300d441d425d8a020972158c301087e0bf214dc245077d0a3e23284fd0ddd0a2e3fa903b123d09de7f5829b096900ae7d8802a82a7323c6438391151d00ae015913481a7324c5d8842d191d00ae2e8845f02ee0b44015815308a637fa015c48f02a609dc2e8803510760b7c01582eb000d00ae0a9848f04ee174401a88a7107600ac145840701a5054e1fc85d10b5e0a3c13b815309e60ac415c880f0aca1d1a15cc28f0ba216bc13b8153056244d416883c909e6159415c82c10d861b046838cf111260f1c13242c19b2a161a15cc28f0ba216bc13b81530562018c15a8419078e20ba158c83920c222820a9c15310650abe22f8921009e1352147c28f0ba236140a186c485331e6c5448c7a851f174422f42778ba238a2137cde30609099e04585cf111d099622a84530199097616a85651aae1b8c6838e7d0dce186c1128f0302c2265a09cc1390539069676b811902a9054e2e8889b00c6069415a81531e8e241a12ccdc70b7501f60ed900880e301f403840cb88a6032a120c329090d08665b28bd702ce31c2106c2e31245082e545845b1f42102a102c7b7198506ee173813f0375080e0ff8ac3175a05a45c941ff83fe2b3c0b18af083ff05840b78bdc83bf2e7c8478c2c83ab022c01941d382da05bc55d41bf888a00ca0ddc23f03a505ae5d68af102d62daa0d9cbab0d9632320d8cfcb041e069a0d5c91108b5069e201866c834b1f54106415382a60694438415382a614844304153834a21c42e781531d2621ba0a9c1a510e2173c2a4885902a6219c2e185351cde214427584491d7a16820a9c1a510e2173c2cc845102a636fc42841a5834a15944338453034e21bc72d8858834f219c27985d110b216bc8638407100a21141458850834b069443785d10b5e216440286bb056a21120d2c1a7034a2a2a0d3c45308aa219c6868860834b1b4c09586311089063e1678149058d061e0228d6b0696073c7d283b1081e3d5c22d41838a060d6a093c4ef0d59047613781db0a7d046e2ce81b1047e0b3469b82b1030e04dc2f3411783b6075208ac1d70ded044e0e88ef4821f0a84151807682170a9c64741078b063c1c14c40f9959605c45a440eb980a0944632405980b2033e224844700c5016606780591191037e6338b6302e22b9a06dc39f18cd035e1f7819681a7002446740cf88aa09c2066c0cd08be033c47b80d501a5033e0678185019a117c0bf817d0a6623d42a881b311f503561a181ab0d99034e47d885f1b6a22441fc8185019a16cc05482e705c6001a067c5970ba2447427981530a1209c44699121099103362e8818511f615242b280cd11ee033c87987e6819b03342e8818511f6152413884eb1ae2112403140cf8ba206140668271019e3b2c11182e30bf1033e06685d1030a23ec13888f5019e127429b885f1b6a16cc44880a9047e0b9c758810900c61c9c224831f0ed62e0c0c48167087a2e5a067c4e100c5033647d85d1030a38541ba86f50e8611bc18e8cf5112236d416b885f0a6e35fc24e875511e9032e76986cf0bb2)))) (q (q (ReplayFast.packedGroup 6 0x1a40438e411e2240f4175813500f2309a0acc069026a026c17180d30942056421990f906e505666b686e70c360b8c3fb84b881a70b8c16f8394816301a40438e411e2240f4175813500f21d42051c069010e3904788903d05d604d403c82c5184d021e0348fcb05d604d40ac80799f42080404380b080d30bac81382a7004e01a403c8fd708b501e61758e1d204e0a9c013806903d201e4163808d034e028a060c199032613c428640a3854e028c5e981f714bd028e181908c80f30bac81382a7004e01a4161821880d3409c0ab87bb09b1009e1759027054e04d40138c3b2116092c74080a31eaa085406080d3042a3874336839900f201a2069c2eb204e04d461d824b03510306125845705ae06cc784866d00b2077c0fb8a8c804f0bac81382a7026e04cc0a0813f01a6115c8608107004e01d480f402782fa0304366874b0d5e009c4068ef50491034e175902701a501a603481f3181104d60e382ea81af13d41d140bd87da029e0c28ee081470b4433e82ea80e72fbc0b28afe80d71d7437e8510808f06dc348816703010096686879908162a2c023806b1c820e1425185050a0601cc0128f81017a0d3429b8e8d1eb1011e3cc8a8b081602147c080bd02560dfc36983851a7a04d41c180a71f521a0c18c81e70146116c27885030a0a3ffc09f808302ee050c06b821b0df6011c0d682eb05e5035e04d82fd071214dc0c482f902e6035c24a84e306490be60ea84810116342447841738aca11540b990250b750a862298455087a343421d40898a06424c044418b8f4a259a02ac1c700a9041e58f8106830f0e44630411184e2033c22183e2820f0a64019405580aa14842e780931cd63d1c17c8215030d015602a817d020e04420b4c4af095a01da088c5cf08b1041e2e785212002144205ec3c1110101fe0b487a080970bbc2e24041983e0552008c06703161f240258457008233045088bc1197a0d740088a9d02962cd478a85fb0cae0eec0d880bd187d004602080670096115c66087c9197a0d740088bc08083019c0c5817d0182012c22b87c9020e05b45de804117760fcc08885070db60d745d080bd0776199433c807f08462c3c1ee814b07be2ee486083ab06d63fb2083c06701262a2c02584570f922d0c5bb8b7506c60d7407384551fb22c240a5801114a50106049897f0f922a2c020805909ea1bd423886608083062c033897f0096115c78483b3081e2a2c5de87c907be018c106845300820c841a082ef020e0a8436643df87be0f745878bb9029643047ff43b3859e135c0f4800086c710b43e4433f9d462b0a0b4c4e7156a05a45a841e583aa001a02cc059030903d617781e4810303d43cb8698804f009c19f808085033f2c3ce427d89ea106a0fdc4fd0dca1a3c31586e70d4a15c413e82810922145c07983350d123e42089c4eb0d91029e0538a8b010a102a069c483054e12ec64380c50766198c2f6811301a62a3a089c2d1202e07dc0fd8af500d23024089836281a7117c0a080d289070a9c3cc84bb0906040608080c48977321c647838702a60e3463f866d08be05f40bf853301660ec2196c7611c560cb225cc2df080d12ae171838a890714ac1ab44818b9e2be2090c5cf024100662e7801888a3173c39243478b9e0d1a172c2e31add04261728108889742a4272442f8b9e130a063c0c7212909962da8264824f0dc428085bd0dc6358c217851f0a36049a006c443001907c629e81f0832309142b040cb870e111c06540f589f2064407a44399d2a3abc12481370d320de2206cdf708b50f9e169863887271184892865c86fb3f2c0ac4363849234021a8c39509720fd217acaeb16ce05945ec42e18ade10ea004c8fb001223fa16ecbdf19260d8c0b4808d15e90b5e2b1846e85ab030439c8f8e8303060427b41db8e5e31f2064c45703b603242ab865c83b7115c16a81db0a210b5622b88a30d9906060c08393071a295a157c2d507dd0a2e7e0850f0b822444230426985ba240a12ac45f03763ac2120c125106908de2a983c30481074e69885b700c503e648781d301f1082e7038e3f00ad029e205820b00de029a0f7c1ef00c507260ed8e88838f22042e7845f02fe024c17a85cf0af215ec22c82af030e38ac8a341878b9e0df422c40938b9e171a048c4f508361bd202fc1c906a20244442818700be21040e380930ab609c20e3c091110a07241a8818708561cdc39d880b0dda3434138856f08aa361c37286e30dd61a3c2eb85db0b4a33ec67f81b51bfe107412c83610896071c0bd83e6839307241a8418790fa00cc1a884450122032c442405f80be21fc04888851dfa1174092823704e104960928186846f0244442841d0065017e1a884ed00be028404888850a9215c41718e651ade435c36c845d098e18542558d1080bf202c1a88d0509821b5c310868f00be44ac3558189093a105c278901d090612ec293852d1ffe10320e4c553006502462e7852104e2072443f84f1110215f442080f70b8e1c44228809110f907262e785c306a215e422e8e3b12da1b0a07ac0950d31039e4ca82551142039c4368237073e444403140e784aa039c11182250392142c14584f1120e127c07a41c9873e104436b868f0a92039c11287f5093a03d44838d7f0d42242a07ac39f04aa228416b8755063a1d0c13488c881cf0b8448582551142) (q (ReplayFast.packedGroup 6 0x24c25884b3082a119427f86cd03fe1c12002c0050b3a014c27881e91dca0e240998440800b008c057858300a613c41c3801701a613bc0418371048a066c0c48fa7000a015477282f1001e050c0d5829680ab13bc05d80551326183c30a867f0c8609ba002d027000a02ec0f089930c1e049434384ff0125014e0458023015e020c189805300d6000c03b811518a602641e581f905ce437402a8fdd02361fec0dc411581060f0c01180af0116014c03581df0006064c09284610126105c2e640778326020c01180af0116014c0358003011e121424f8125012501ae1cd809708b208f42138425021e01dc0358151029604543a8402387da008c1f68083006610bc230817d02fe14cc0c98e4d00060dd435f42198ae20b820bac42b094a0f0c192408187b6020201dc03d007605d20b9c453004a0fba02ac05502e500ce02a803281a70154069407980aa01e2053c055014d02f602a80bc80b3015402c420b80aa11da102c05506a1002602a800883ef01541fc40e780aa039a0f3c05504a9079602a82b88057015401540cd80aa03320efc0550895014e02a8052806b015401a41d580aa17920e3c055069d061602a8184837f015473b405180aa01420cbc055032d06de02a84b4836701541ea41a980aa3ac20d2c0551875066e02a849a83270154234418f80aa2172094c0550601048e02a82fc8233015417f411180aa2192081c05507ad032602a83c8817701541e340af80aa0efa04cc055076d024e02a83b4810701541cf407f80aa23fa039c055105901be02a888e80cf015446f406580aa23c202bc0550fc901063b8814301f100c6172845c803f08146dd401b8036007c2e7803100060dd41fc80bb0e8500c6018806f070e1ea4020866d010610342a14041808e047c0d2401f80361dfc00f836d06ca228c26a8f18803f10a402a801b003e0dd41fc80570e85007e214811f024600c400d80250006007c020866d0e9222a41c680731709010602a801b01760ccc73984f10561007e0aa804102ba0afc00f40318efe00c200dc77f003600c622b85570d99006e00d8545003601fc03780671c82024c01280650f5202ec1ba8e1508de0c844528cf504ca2844018406580fe019c042874300060264023401b80de047c7f28103023210a400d83690e8602ba020c3a7031d007e3bf836900ca0ccc19586cd134a007c31380408047008c064837509ea01543bf8e152042229467a8ecb08da3bd40198a1081931ea401140bb86d210a480f80579c2a229467a8ecb1afe0822011c0250046105c3a1805700aa15342b2858b0d8233c4053405780aa10bc2258c8e804704a40c985cf085200941b480bb00461d0c225841d0221008e05d8129032610a41b490030efe351c050847f201200947d484170b9e1d0c88780030046033c270842f064a015c77d80bc817704a40c9842906d2400c3bf8d47014211fc80480251f52032420b87430756443c001836f0176018c0cd842f06521c64192419b8336074c0d486d70ad2373205dc74300060ec401285cf0176152469886d70cde06cc243823702560ee476441b39a621b5c34782ad01cd02ee01285cf085e02ec0d6c41d07c502ee2b28743000600cc66a8cd719c6333c5fa831b061e02ec24487728353236446d82e30415066e2a58549067106662698508832704a4064900300de3ea4214851109aa0da41c98003099219b41d6418f8992000a0b9c225078d059e3369121133d05666698aab071e337209bc803008a20d209ac43d09520b041c540b187ea1b841c540a38b6a00ca043c2530a2e096a02fc04507c100ce0128184800700cc0018055075100ce0128055000623240df803305c63b9c04380a2806700cc02f82e300060b9c0f240a38dba176c02a80031d5a208a043c1770006075422f403380aa000c2a482e303c625cc3688d1719ee009446440038066016c001403380061154229802504e213b409288c50a920b92001c00304e211540198ee1004a1b8c05183568067000c138845500660d4c16f80870ade0962043c033010e0d54122844f0686088c1148225044e0d640f4902707ee0bc4772800f031e050c1a5819d1f4e1e8c0bc86bd1d361cb2019c00304e2021c1aa90dd06b22254373861b0dca140422a8d4f00661a3c33a834919da10c4245834a8147341c0514003804a0d5c058808706aa160c2298ee10dce1b8c30d8d631a0e000c1a980a1047a00cc1e180a305ce43742ff835902561fdc21b809b06de0eba051c64100bd000e012835708a63b8437585db0dd2180c372868f0dce1a942b280b107da021c1aa83e70a9e33fc2af805f06c20b7c63c8dff036a09841ac817b0446089c1fb821f1dca003c1a5809b025606740ba80031901021e0438271014602c627e81250695028e012835708a609e42da85bf0dca136c04382710c5600941ab857101460d4c1198deb033a35ac1a58465094e00ca051c2790b6a3ac40198279037615344eb89a2810f09e422a80a30b7e1b943158edd06a61ba4301867501ee15c42da802506ae0f1415d83fd00be0cd40438eb106de04ac0ba809b0759028e22a85b5098a00941ab82bb00be1a9c043c2790dca1b8c3158d631dba3e74351835280db0b7c255404980d204d41758e1d010e04dc099903d1c8201b405180b102ce0c040ac80491d96140c0cd824682cf) (ReplayFast.packedGroup 6 0x5e87c800480170064018800b002e0f82005c0190062002c014859d000a1594031805500b643743a08133086a02940ce9043024a0f4a02ac0190062018c002843d21fe04941f14017803200c4005802900c6153400284fd002e015402f89a2802f00640028d6d0dd6176c372868f0cea1b9c30d84fd0062002c014856500c611ac13c90dd086a089405287f7033e027400b83e30146068467685e10691005e00c80051ada1b9c30d803109fa002c01490dd086a1fdc04d80630b06024481f8003002e01ee18b833c8053018c00281ef07de39f412e86351b5e10d46f086eb005235b41f0400b8032001401880630256015402d83ef04f215342b2847508d6093415781e304ba10d403d841f083210841f1812f025a023c6ab85b91e6a1b9c37186930cd61b043528d070a52148c11d802907c206f404085e31b26177c2ea868b0bf6002c2f48c4103463204187831107d60aa422640299afe14dc19e849d09d211e4014408f8126001203dc03100320014031807b011e024e27e812507c1023e002854d134502060bd8229061501ee00c803100c606b4002405b8a9a00142b280a11dca428c21a81f921c202941f180a30dca10c420c86750d1e0f842c3848b069101560d481ee806300c400c800500b6114c04c86e31ac6341c02a800306e2110c049823f05ce409c19d81a5025606ec21b851513ae3d8202ac00508a6026405084f5012a3664860841b114a0c9c02a8677024600ac00284530dca1b8c33a8d0700f61904092844908ba3854508851903f60fc413d8b7a80ab0c9c17d8097011e13d404a800508a6043c04c805501021b9c0c48f3905a21854330822303f9024e320831e80f7001401584cd0c820fec224405b80620064050807909ea02546cc90c100b607c403d8fad050101ee04b84f5000a0284193807b202a1b6c07786f104ea0a8c16884cf0aca1b1a03dc5250d09016e860809709ea0254050859d05ce016c201837905f602047ea810f20120a0a03cc0050336000c1b88443079e159428090e109de02940f086e7051e1a5c0ce832908c6126419c405b85ce08fc00282c9025604cc229809908721b8c0018d6306e2110c21b83cf0a36147c27785908063006400280a108a600c402d823f05ce02643718d631d6e01ec09581a91d2a3b9408480f900f20df203dceb7053601de09581a480b700141e18ec508a615942a68e630fde000c44c866b06ea098c18e83e507d6105c072837b0dea28e4204403180320014018831f041a1b82018c019000a114c77086e31ac60244002845300060aac093812b13920f3a00cc05b00620064171807a80330b8c2088019044a37e200cc01921ba0d1a00cc03100ee016c2a484110dae1b443478d170c82099c11f81a50032017e0dd89d680b701f4018c549010601dc049902705c625cc3688d1709da039c02d8265024a017c018409381ce15942a480bb1e4e020c03b80a1012613b42ce823f034a3bac49681bb026609941d0845b0ee2105c1ff8215097e127440640bb8106024c057c59d03d2033c2018002812713b42a480e700b60b94132812510d200c2041c0e709da15942a482e521e6016c3f8812504c900667c8801880ef020c16882e700ee01ee2a489730da201ec133408380ee01f62b28083082101ee68b864080ef039c17382d10a9201dc4b986d119e2345c6c38891019a01ea03bc2d10a9225cc3688cf101ce0b9c68b84ed024a00c403d82d10a9225cc36880e71a2e017e354805382c6138a022c54901c233f2014c02908e6017c03b82a300fa08f402280050a0e140c24e805308b6000c87e817f029e024c348816908a635b43ff8f2881333b8400240938a96001415986e480ef141c281805500ee024a03ec02908e6141c28188fd00fa01541978093800643f414c407d8a06141c47e9003039e3faa02fc029047a11cc37c811700be0bb4801405f805208f402284730a0e140c02990fd000608f413a800508b6052c3488453030a3bf402f405380ee0ba422d40298a0e00a408e8243047e014c0e4825f2209014e08e823f04da014c0a5813f04160b62029c123184d00a602282e703de014c049807d0051024e173802b08b6050c0a6820b060900a6173802b078611cc24e841700a600a419b80028053140c1ce809500ee0ddc0a8802880a711cc7d68e151ed9011602980450aa212740458e650dae1a3c828818e808b014c050849d008a0b9c77b86d70e1215a409081f90235011624e81b71c0e1b5c34789251c7615a4090804500cb022c0324053893a014c0f580030a060b8c782875480ef035c1d38377200d015637c815112ed014e2a884730a061274029831d1eda401c1b583150eaa0b441d1809700aa043c37c405380c6014c03b40838da233c47244077874e01ae065800280a71274029807705ce01aa03bc23d05d2127437c811704ea051403590dd09e6428c7e58f0f08261ccc001406b8aa208340708e0680a71544281849d00a601562b2811d046208fc1068e65097a1b5c36e83d11085014e2b282d1029e381c36b868f08b6105c25f4005820600140cb80c90116079c0d940058206009404180050132014c629800280a7022c011ce230dea08ac3584005800a02440014005804602bc2ce805309e2022c2c1808307860e1c1b8844309de005c00280bb03c204947ed850f0516))) (q (q (ReplayFast.packedGroup 6 0xbac5f0400d844209cc09d800d1151005600a8011049a03e40128041027e03ac7d38d010ff6379c3ba401580124102008c24d054e002400880150062023423d81bf025207dc001866d00d22a040c38c6480630054008824d054e00c401a8d3f09b100d6153814d02521eec01380da80630054008824d054e002401881230252167410b8215034e11ec288866108ae005c0834031802a00440ab8155005a167415e81a6805b09341774015802209341538009002a00941018123025207a40168aeb15e22bcc5778ac306be10b40b680e71566115457a87bb08ae2ab47ec8aec805b080c0168e8101ba0b340a7803102de32146468c91151a02ac1af8729201e3fea018cbab14b62ea45d780b7072213ec80c402d82d605bc19f4015802209341538009037e04a4103802d028204fc082879f01be00c400a8c8519222a34055835f0e52403c80c403190ea00241268aeb15e6291c5598aad06be02dc1c8810d04a20ef456e86651f4e00fc56f4015820a05c400a8b66805b2d3c22d4015828204143cf8a51013e4062008c009002a09341538011218218140014011801209341538011005a0524018840305d62752018c009006100b62ce8403000600b414c8031a24200be3369040805b16742018133002e165412481430f52116a00bc40307560d6c27880b280230024008801589ae137426f894508da0eba008c24d054e002400a8025174e31bc4ed8c7318e200446358163080601643dd835f17ae0fb458d84571fb231b200acd8f032a13540cc8fdb0522000c1d780b3034e0a62006c2e30051002600680030012009424e824d020200a42b48d050e6a1b5a006c009093a00342aa80150b6e0a9436b401580120034275802501ce0b8c1f4400d8012127401280050ade33fc77d80bc801309340048017000a00b40018015043210ec01283e3000a0c94019800c802b04941268009002e00b40018025002a127415388d3008600bc0b381da805f001422982a1119a0f82016c025002a13d4145802c802f0024126801700060a9c016c37503ee024417582ef18b9005e004849d05c613ac7f080450dae1a3c01b912b00a2049408840098012141c0ec8017005a11841b684270e560ec47d58786805b141c0274017893a009400b849d0012141c0ec824d005a00941268101007100b601280e7006a01fc00d84b10d9a118200bc005014e3bec38a4009804a127400b802d00123b2c0488003005215240e986d70d1e1c540184009862609347b78025005209142ce849d005e0dd41c08009024a0f2c1e685e70daa0e2424980890761002612685490006074c36b868f0e2a0022017c3130a060094014859d087e060c1bc81f90006002413280cf005d00b6287892108b213c4122845f01aa0eac189802d0035005e1268017018900b61b3858309e2134c1f88276802f009424e824d0a060bac0168125002e366404a847d007500b6014812104ca00b201dd0c1012e160c45286f50db60e2421380fb0689005e00b8003006200e62a4800303a61b5c3478714806301942b38036805f24c43688cf11d86361c3ed87b3049e1fa2016c54901d224ac36184b71f0500ae2b28029001610443688cf109da15247248ee105ca09041324029801600a4015838b000600142b290e9064500ae2a780050aca00a400182df21f200ac1f6802d086a123423384531c9243a412c8dff0dca02e40bc868f0e2a163467d402d80560fb400280170052000c00a90271dca050c0168453011e275c2af402d9dca04ac00282df0a9e159477082591bfe1b9c37286e9044602e40bc8de10c421a3c30180190e2a33ec01d849d06c20a7c28690e901da13c419e402b800a005c16f8565002a002c05380a30dca1ba412c8dff0c421a3c3018223044e006467d802b204e3b94178800f025605247d3803b1de61cb2015c00521f2101420e83ce8053024400b4019805a00bc0434017800a002c00b83ef07ea159400c81731c92096437282230d1e1c5424e80290cc2000a014c0050aca43a418f401980160baa00bc00b05d6001400580b1000a0b4c11a85650a9e02b402e82b51efa132c15b861d0c7a1b0412b83070e2a034405c81c306c238c43708474802b002c00a81ef002e001410280190d4e1b9431587e1033a1a3c11986ab22561274015841904d6146474e82da8033001422491091dc1005e2298004802b002c002801508a60a840c2838b00da023c6ba82330dd624742ed8d32802b005c00280910016066c04c86e50dd61884315868f0bb600641c5843d00da04d42b2854f0e2a33ec11987e106120c1c12b849d06c2067400a83d91d3a3a5c1f0401981321b8c6b1800306e21a7c00280990dca1bac2ed86e31ac61a3c33a862b0aca006424b848f072e101c0f4803900523d8428a8517086e057c13f402983d200e40188307044e015413f851720a20d84014405582f605e407b815f0cf610dc1b08e26806305ec0bc81e9054e0b44034803100b609fc768805480b7148c1188077086d01560bb80f302ca1ebc63182f50a0e08442ba81c115e500e6184830d00630b4403482a7044607cc10e8fa7180d00a68288307010206d4113867b01ee0f141fe80390471006600285650d1e0b7c38a8cfb06120c1c1b0833b002b153c315862109a200542894017800a002c15382070252005c1c5845318e1) (ReplayFast.packedGroup 5 0x72c026901d06f1003e00080af010500360148011001a409c0418001088a01f42aa82f700ad00360068029001e0004222806f0aaa08d40988268801f34143688cf100220024007820705961c3409c400f9a0a1b4468b868108a6416414e400d8052000400680cf0005003607380090aca341436e85db0dae1a3c3308223186e33ea000c00d001e00040088285051a0a24004824d128a086c78880131ef20b3c720801e8027003c006824d000200244a2801105120a3410d82ef05d6004a007c001049a34fc0078c6e80273de400c400f801200340008015208200441498009049a005c0098021005a003c100801d018100860ad8661005d005e0048011049a005c0ae80bf1f96003c330804a802f00244a2802d0b3a0afc0d38154802b0034000824d01d600541778bdb01d6003400080110526003c15f81551f96005a00ac00900220a4c0ee847b049a1b34177800f075e0b541a0880c801b00040068c8f002a00841688177044600940148d7d1dcd00860008015001a05fc0be8011049a00c407581d11a0208bc00e8021004a409c6468d35027a0bac3be8bb5042a05bc57b403186620002013ccf9204d006608c8c96802f2bbc0b08baa802b116c0008011049a047c00d80ff084a03c4116801501863f2c3c440159bee0002006c24d2175000600a800d000200441268d9f1e2205f485f8287212a379c0184015801a0004126801505de0bac0eb8ef5192d00560619095041e075c77a8011049a06440d5400d80124104004851108f62514330850d000619b4269800d08ae005c023400d800209340068f111c82002433080030a22009401485551b821b5c310850d09e23e643368011002a0bc44d040158012093417782eb20fe3044654801918662dc46578a93194a03640e2894b028e00f405a8dda801b000412680090a1a13c4330866d1f823c4400a832d0006144401280290aaa370436e85db001a1e0c168909c801b012400640158012143426986610cda251423d8011049a3b9417782eb002e003664f8a93176a01c46524001801200042888011001a030c0008009033213540d880d701fa000c14a82151dea01d47ed832d053100060068011004e005428283a5052a232c49d82130001009e006800908f6251401386610a1a000c33684d3002e0604348816d035d009e004894508f60034008824d004a198428680030cda134c01b8039028604fc0138017204e00d46194039801a0214008824d01ea0bc4637403780121984006866d004a0214126820101ea00dc15f8c6e806f09340248c64806b09343ba80c100c207d42d54015811a063414a400d802a0934006803185de)) (q (ReplayFast.packedGroup 4 0x13ac00580010012032c00385a700c6152417386d11ae233c4770800d00a63a12006c12508b900260098001001e001400880030b06033c07382e30a92044c36e85db0da219fc0719099038d0006000800f000a0044001800b002609e427580cf0a920034073800903c900366b8800d1259002e00084eb0016152422882e501960902009c0010026002c01581d4802700140088003019e004c0f3810a8027048c662401180460004005802b08a1001601480050046000a002c387000a00a4007812500121c9c008845302ce0562008c00500c601ec1f04009801213c47ed85330a1e12c43bd817f0f161182007c00f01ce018c0d6800f01ce159413285bb0dc6175c73f8062801f000400780050aca00a4011800306e205d40198e4921d21b8c19183251ac602846b381cd086e0c7c09580791dca079a007c00f0022022c00d8458802301ac000800f004600ac045400f8002003c0018023001600ac039400f85c6032c200806680130024213801a801b00040548453026d00260be845a80030b7c126800f001a08246cf8001001200446c780028023001c0a98c75029e0b72007c00100121442006c00100220934062802708bd0006012800d000200a412682ef001e111c001824d05de004413e859d0012100c33090c1057a07b40c58d01018e) (ReplayFast.packedGroup 0 0x12800f000a0b8c0088003019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24470 : (runProg 6 (evenMask 217) (s24470,get4 s24470 0) p24470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h22 h28 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h111 h112 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u112 (R u103 Z2064 103) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5312,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1100 22),(R Z6554 u110 110),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2219,(R Z7512 u28 28),Z2219,Z2219⟩,Z3427⟩,⟨⟨(R u65 Z202 65),Z5527,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6829 u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2608,(R (R Z7717 u28 28) u64 64),Z2608,Z2608⟩,Z3735⟩,⟨⟨(R Z540 u79 79),Z5816,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z7026 u64 64) u104 104),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2821 53),Z4246⟩,⟨⟨(R u1 Z814 1),Z6262,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7267,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z3040 121),Z4614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5361,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1181 u119 119),(R Z6626 u64 64),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u60 Z2258 60),(R (R Z7587 u28 28) u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3566⟩,⟨⟨Z310,Z5565,Z310,Z310⟩,⟨Z1422,(R Z6862 u64 64),Z1422,Z1422⟩,⟨(R u60 Z2674 60),(R Z7747 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3786⟩,⟨⟨(R u68 Z586 68),Z5970,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1734,(R (R Z7124 u28 28) u110 110),Z1734,Z1734⟩,(R u57 Z2927 57),Z4311⟩,⟨⟨Z935,Z6350,Z935,Z935⟩,⟨(R Z1973 u104 104),(R Z7334 u31 31),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3179 u64 64),Z4692⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5419,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1270 121),(R (R Z6706 u64 64) u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2347 u111 111),(R Z7658 u31 31),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3616⟩,⟨⟨(R u68 Z365 68),Z5678,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1484,Z6917,Z1484,Z1484⟩,⟨(R u53 Z2726 53),(R (R Z7788 u31 31) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3858⟩,⟨⟨(R u78 Z680 78),Z6042,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1796 103),(R Z7177 u28 28),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u121 Z2943 121),Z4390⟩,⟨⟨(R u4 Z980 4),Z6462,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),(R (R Z7367 u31 31) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3244,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5475,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1326,(R Z6784 u31 31),Z1326,Z1326⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),(R (R Z7691 u28 28) u104 104),(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3677⟩,⟨⟨(R u65 Z431 65),(R Z5762 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1513 32),(R Z6971 u28 28),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7845 u64 64) u110 110),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3881⟩,⟨⟨(R u15 Z707 15),(R Z6166 u64 64),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),(R Z7237 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2981 121),Z4506⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z6517 u28 28) u110 110),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2151,(R Z7449 u110 110),Z2151,Z2151⟩,Z3352,(R Z5272 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5326,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R Z6566 u64 64),Z1148,Z1148⟩,⟨Z2230,(R (R Z7521 u28 28) u64 64),Z2230,Z2230⟩,Z3500⟩,⟨⟨(R u65 Z214 65),(R Z5545 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1373,(R Z6834 u28 28),Z1373,Z1373⟩,⟨Z2619,(R (R Z7723 u28 28) u110 110),Z2619,Z2619⟩,Z3741⟩,⟨⟨(R Z545 u79 79),Z5830,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z7044 u31 31),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,(R u120 (R (R Z2906 u104 104) u119 119) 120),Z4258⟩,⟨⟨Z864,Z6294,Z864,Z864⟩,⟨Z1928,(R (R Z7282 u64 64) u104 104),Z1928,Z1928⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4628⟩⟩,⟨⟨⟨Z35,(R Z5377 u106 106),Z35,Z35⟩,⟨(R u32 (R u22 Z1196 22) 32),(R (R Z6658 u104 104) u110 110),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7638 u28 28),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3574⟩,⟨⟨Z334,Z5579,Z334,Z334⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z6880 u64 64) u110 110),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2689 u56 56),(R Z7759 u110 110),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3800⟩,⟨⟨(R u68 Z592 68),Z5989,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1750,(R Z7133 u110 110),Z1750,Z1750⟩,(R u121 Z2931 121),(R Z4330 u106 106)⟩,⟨⟨Z950,Z6362,Z950,Z950⟩,⟨(R u103 Z2016 103),(R (R Z7347 u28 28) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3183,Z4707⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5429,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),Z6734,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2365,(R Z7664 u111 111),Z2365,Z2365⟩,Z3632⟩,⟨⟨(R u68 Z377 68),Z5686,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1496,(R Z6926 u104 104),Z1496,Z1496⟩,⟨(R u53 Z2731 53),(R (R Z7805 u104 104) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3862⟩,⟨⟨(R u78 Z686 78),Z6062,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1805,(R Z7184 u110 110),Z1805,Z1805⟩,(R u60 (R u57 Z2947 57) 60),Z4414⟩,⟨⟨(R u68 Z999 68),(R Z6477 u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2121 121),(R (R Z7392 u110 110) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3263 u111 111) u119 119),Z5230⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5483,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1330,(R Z6795 u28 28),Z1330,Z1330⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7696 u28 28) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3696⟩,⟨⟨(R Z461 u14 14),(R Z5774 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1533,(R (R Z6983 u28 28) u31 31),Z1533,Z1533⟩,(R u53 (R u22 Z2760 22) 53),Z3885⟩,⟨⟨(R u15 Z714 15),(R Z6190 u28 28),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1859 68),(R (R Z7244 u28 28) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u60 (R u57 Z3002 57) 60),Z4511⟩,⟨⟨(R u117 Z1064 117),(R (R Z6529 u28 28) u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2160,(R (R Z7460 u31 31) u64 64),Z2160,Z2160⟩,Z3359,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,(R (R Z6592 u31 31) u111 111),Z1160,Z1160⟩,⟨(R Z2238 u111 111),(R Z7527 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3528⟩,⟨⟨(R Z250 u14 14),Z5551,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1379,(R Z6839 u31 31),Z1379,Z1379⟩,⟨Z2639,(R (R Z7730 u28 28) u111 111),Z2639,Z2639⟩,Z3763⟩,⟨⟨(R u4 Z555 4),Z5856,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1672 1),(R Z7084 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R (R Z2910 u104 104) u119 119) 120),Z4282⟩,⟨⟨Z899,Z6309,Z899,Z899⟩,⟨Z1939,(R (R Z7291 u64 64) u111 111),Z1939,Z1939⟩,(R u57 (R u53 Z3116 53) 57),Z4642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5389,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R Z6674 u110 110),Z1235,Z1235⟩,⟨Z2318,(R Z7643 u31 31),Z2318,Z2318⟩,Z3591⟩,⟨⟨(R u4 Z341 4),(R Z5664 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,Z6902,Z1447,Z1447⟩,⟨(R u120 Z2704 120),(R (R Z7765 u64 64) u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3806⟩,⟨⟨(R u15 Z615 15),(R Z6006 u104 104),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1763 u106 106),(R Z7140 u31 31),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2935 121),Z4350⟩,⟨⟨Z958,Z6402,Z958,Z958⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R Z7352 u28 28) u64 64),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,(R Z3208 u110 110),Z5194⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5448,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1305,(R Z6753 u28 28),Z1305,Z1305⟩,⟨(R u15 Z2414 15),(R (R Z7677 u64 64) u104 104),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3642⟩,⟨⟨(R u1 Z396 1),Z5700,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1500,(R Z6937 u31 31),Z1500,Z1500⟩,⟨(R u117 Z2738 117),(R (R Z7814 u64 64) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3873⟩,⟨⟨(R u78 Z695 78),Z6110,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1822 4),(R Z7193 u31 31),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2951 57),(R Z4474 u106 106)⟩,⟨⟨(R u68 Z1008 68),(R Z6493 u28 28),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2128 121),(R Z7412 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u120 (R u112 Z3304 112) 120),Z5249⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5498,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,(R Z6802 u110 110),Z1337,Z1337⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7702 u28 28) u31 31) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3713⟩,⟨⟨(R Z490 u106 106),(R Z5782 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1590,(R (R Z6989 u28 28) u111 111),Z1590,Z1590⟩,(R u120 (R u117 Z2780 117) 120),Z4198⟩,⟨⟨(R u15 Z723 15),(R Z6218 u110 110),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 Z1879 53),(R Z7253 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z3012 57),(R Z4566 u106 106)⟩,⟨⟨(R Z1070 u86 86),Z6537,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2194,(R (R Z7475 u104 104) u110 110),Z2194,Z2194⟩,Z3376,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,Z6610,Z1172,Z1172⟩,⟨(R u60 Z2245 60),(R Z7543 u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3538⟩,⟨⟨(R Z277 u86 86),Z5558,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1390,(R (R Z6850 u31 31) u104 104),Z1390,Z1390⟩,⟨(R Z2662 u119 119),(R (R Z7738 u31 31) u111 111),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3780⟩,⟨⟨(R u68 Z574 68),Z5954,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1700 65),(R Z7118 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2920 57),Z4306⟩,⟨⟨(R Z915 u86 86),(R Z6326 u104 104),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1957,(R Z7301 u104 104),Z1957,Z1957⟩,(R u121 (R u117 Z3142 117) 121),Z4685⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5396,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1250 57),(R (R Z6692 u110 110) u111 111),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7654 u31 31) u104 104),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3596⟩,⟨⟨(R u4 Z351 4),(R Z5671 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1472,(R Z6911 u104 104),Z1472,Z1472⟩,⟨(R u53 Z2722 53),(R (R Z7772 u31 31) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3835⟩,⟨⟨(R u78 Z634 78),Z6022,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1788 u39 39),(R Z7166 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u121 Z2939 121),Z4374⟩,⟨⟨Z967,Z6442,Z967,Z967⟩,⟨(R (R (R Z2054 u39 39) u48 48) u56 56),(R Z7362 u31 31),(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z2054 u39 39) u48 48) u56 56)⟩,(R (R Z3233 u31 31) u64 64),Z5208⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5467 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1313,(R Z6760 u110 110),Z1313,Z1313⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R (R Z7684 u64 64) u110 110),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,Z3649⟩,⟨⟨(R u65 Z418 65),(R Z5755 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u22 Z1505 22),(R Z6943 u111 111),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u117 Z2747 117),(R (R Z7838 u104 104) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3877⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z6146 u104 104),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1833 4),(R Z7199 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2955 57),Z4482⟩,⟨⟨(R u68 Z1015 68),(R (R Z6498 u28 28) u31 31),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2140,(R (R Z7438 u28 28) u104 104),Z2140,Z2140⟩,Z3337,Z5257⟩⟩,⟨⟨⟨Z175,(R Z5522 u106 106),Z175,Z175⟩,⟨Z1341,Z6821,Z1341,Z1341⟩,⟨Z2582,(R Z7707 u28 28),Z2582,Z2582⟩,Z3727⟩,⟨⟨Z517,Z5794,Z517,Z517⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7000 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u117 Z2785 117),Z4222⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6250 u28 28),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u117 Z1905 117),(R (R Z7261 u31 31) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z3036 121),(R Z4588 u106 106)⟩,⟨⟨(R u22 Z1091 22),(R Z6546 u104 104),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2210,(R (R Z7487 u64 64) u111 111),Z2210,Z2210⟩,Z3415,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1101 22),(R Z6557 u111 111),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2223,(R Z7514 u28 28),Z2223,Z2223⟩,Z3465⟩,⟨⟨(R u65 Z206 65),Z5530,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1368,(R (R Z6830 u28 28) u31 31),Z1368,Z1368⟩,⟨Z2609,(R (R (R Z7719 u28 28) u104 104) u110 110),Z2609,Z2609⟩,Z3737⟩,⟨⟨(R Z541 u79 79),Z5823,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1620 32),(R (R Z7031 u110 110) u111 111),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u120 Z2896 120),Z4247⟩,⟨⟨(R u65 Z840 65),(R Z6270 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z7268 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3041 121),Z4618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z6630 u104 104),Z1182,Z1182⟩,⟨(R Z2264 u48 48),(R Z7596 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3568⟩,⟨⟨(R u103 Z317 103),Z5572,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1423,(R (R Z6871 u104 104) u111 111),Z1423,Z1423⟩,⟨(R u60 Z2675 60),(R Z7753 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3787⟩,⟨⟨(R u68 Z587 68),Z5982,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1735,(R (R Z7127 u28 28) u64 64),Z1735,Z1735⟩,(R u57 Z2928 57),Z4312⟩,⟨⟨Z938,Z6354,Z938,Z938⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7342 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R Z3180 u64 64),Z4702⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5421 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z6708 u64 64) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2353,(R (R Z7659 u31 31) u64 64),Z2353,Z2353⟩,Z3617⟩,⟨⟨(R u68 Z366 68),Z5679,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,(R Z6921 u28 28),Z1485,Z1485⟩,⟨(R u53 Z2727 53),(R (R (R Z7791 u31 31) u110 110) u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3859⟩,⟨⟨(R u78 Z681 78),Z6046,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u103 Z1797 103),(R Z7179 u31 31),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u121 Z2944 121),Z4398⟩,⟨⟨(R u4 Z982 4),Z6466,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R (R Z7369 u31 31) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3258 u111 111) u119 119),Z5226⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5479,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1327,Z6785,Z1327,Z1327⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7692 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3690⟩,⟨⟨Z436,(R Z5763 u106 106),Z436,Z436⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z6978 u110 110),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨Z2753,(R (R Z7849 u110 110) u111 111),Z2753,Z2753⟩,Z3882⟩,⟨⟨(R u15 Z709 15),Z6174,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1848 68),(R Z7238 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2998 u106 106) u124 124),Z4507⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R (R Z6518 u28 28) u110 110),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2154,(R Z7452 u64 64),Z2154,Z2154⟩,Z3353,(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1151 u31 31),(R Z6570 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2235,(R Z7522 u31 31),Z2235,Z2235⟩,Z3505⟩,⟨⟨(R u65 Z219 65),(R Z5546 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1374,(R (R Z6835 u28 28) u110 110),Z1374,Z1374⟩,⟨Z2623,(R (R Z7726 u28 28) u64 64),Z2623,Z2623⟩,Z3745⟩,⟨⟨Z546,Z5831,Z546,Z546⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z7048,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u120 (R Z2907 u119 119) 120),Z4266⟩,⟨⟨Z879,Z6298,Z879,Z879⟩,⟨Z1933,(R Z7283 u110 110),Z1933,Z1933⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z4630⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5380 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u120 Z1215 120),(R (R Z6662 u104 104) u111 111),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2295,(R (R Z7639 u28 28) u110 110),Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u4 Z335 4),Z5580,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1444 u124 124),(R (R Z6882 u64 64) u111 111),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u120 Z2693 120),(R Z7762 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3801⟩,⟨⟨Z599,Z5990,Z599,Z599⟩,⟨(R Z1760 u106 106),(R Z7136 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2932 121),Z4334⟩,⟨⟨Z952,Z6370,Z952,Z952⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R Z7349 u28 28) u110 110),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,(R Z3205 u110 110),Z4730⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5430,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1280 121),(R Z6737 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7666 u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3633⟩,⟨⟨Z387,Z5693,Z387,Z387⟩,⟨Z1497,(R Z6928 u110 110),Z1497,Z1497⟩,⟨(R u53 Z2732 53),(R (R Z7807 u64 64) u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3864⟩,⟨⟨(R u78 Z689 78),Z6070,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u103 Z1808 103),(R Z7185 u111 111),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 (R u57 Z2948 57) 60),Z4418⟩,⟨⟨(R u68 Z1002 68),(R Z6482 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2123 121),(R Z7402 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u120 Z3292 120),Z5233⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5486,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1332,Z6796,Z1332,Z1332⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7699 u28 28) u31 31) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3707⟩,⟨⟨(R Z462 u14 14),(R Z5777 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u78 Z1536 78),(R (R Z6986 u28 28) u104 104),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2761 53),Z3886⟩,⟨⟨(R u15 Z716 15),Z6193,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1860 68),(R (R Z7245 u28 28) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u60 (R u57 Z3003 57) 60),Z4512⟩,⟨⟨(R u117 Z1065 117),(R (R Z6530 u28 28) u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2161,(R Z7462 u104 104),Z2161,Z2161⟩,Z3372,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5338,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,(R Z6594 u31 31),Z1161,Z1161⟩,⟨(R Z2240 u111 111),(R Z7530 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3530⟩,⟨⟨(R u78 Z256 78),Z5553,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1384,(R Z6844 u110 110),Z1384,Z1384⟩,⟨Z2649,(R (R (R Z7731 u28 28) u64 64) u111 111),Z2649,Z2649⟩,Z3775⟩,⟨⟨(R u4 Z557 4),Z5862,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R Z7107 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2914 57),Z4290⟩,⟨⟨(R Z911 u86 86),Z6310,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1942,(R Z7296 u28 28),Z1942,Z1942⟩,(R u57 (R u53 Z3122 53) 57),Z4643⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5391,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),Z6682,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,(R Z7648 u110 110),Z2319,Z2319⟩,Z3593⟩,⟨⟨(R u4 Z345 4),(R Z5666 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1469 u31 31),(R Z6906 u28 28),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u120 Z2705 120),(R (R Z7767 u64 64) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3823⟩,⟨⟨(R u78 Z631 78),Z6010,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1764 u106 106),(R (R Z7141 u31 31) u110 110),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z2936 121),Z4362⟩,⟨⟨Z961,Z6409,Z961,Z961⟩,⟨(R (R (R Z2051 u39 39) u48 48) u56 56),(R Z7353 u31 31),(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z2051 u39 39) u48 48) u56 56)⟩,(R Z3209 u110 110),Z5199⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5452,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1309 u28 28),(R Z6755 u31 31),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u15 Z2417 15),(R Z7679 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3644⟩,⟨⟨(R u1 Z398 1),Z5701,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1501 32),Z6938,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u117 Z2739 117),(R (R Z7816 u64 64) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3874⟩,⟨⟨(R u78 Z699 78),(R Z6126 u28 28),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1825 4),Z7194,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2952 57),(R Z4475 u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z6494 u28 28),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2131 u106 106),(R Z7423 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3317,Z5250⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5501,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,(R Z6805 u64 64),Z1338,Z1338⟩,⟨Z2560,(R (R Z7703 u28 28) u31 31),Z2560,Z2560⟩,Z3718⟩,⟨⟨Z493,(R Z5788 u106 106),Z493,Z493⟩,⟨Z1592,(R Z6990 u28 28),Z1592,Z1592⟩,(R u120 (R u117 Z2781 117) 120),Z4206⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z6226,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u53 Z1891 53),(R Z7256 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z3013 57),(R Z4570 u106 106)⟩,⟨⟨(R u22 Z1087 22),Z6538,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2196,(R (R Z7478 u64 64) u104 104),Z2196,Z2196⟩,Z3380,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5355,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1177 u119 119),(R Z6614 u110 110),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u60 Z2250 60),Z7544,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3540⟩,⟨⟨Z281,Z5560,Z281,Z281⟩,⟨Z1391,(R (R Z6852 u31 31) u110 110),Z1391,Z1391⟩,⟨(R Z2665 u119 119),(R (R Z7740 u31 31) u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3782⟩,⟨⟨(R u68 Z577 68),Z5958,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1703 65),(R (R Z7119 u28 28) u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2921 57),Z4307⟩,⟨⟨(R Z916 u86 86),Z6330,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1969,(R Z7303 u110 110),Z1969,Z1969⟩,(R u121 (R u117 Z3148 117) 121),Z4686⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5407,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1253 57),(R Z6694 u110 110),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7655 u31 31),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3613⟩,⟨⟨(R u4 Z352 4),Z5672,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1473 u31 31),(R Z6913 u110 110),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u53 Z2723 53),(R (R Z7773 u31 31) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3837⟩,⟨⟨(R u78 Z635 78),(R Z6026 u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1789,(R (R Z7167 u110 110) u111 111),Z1789,Z1789⟩,(R u121 Z2940 121),Z4375⟩,⟨⟨Z970,(R Z6450 u28 28),Z970,Z970⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R Z7364 u31 31) u104 104),(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,(R (R Z3234 u31 31) u64 64),Z5214⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5471 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1314 u28 28),(R Z6768 u28 28),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R (R Z7686 u64 64) u111 111),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,Z3651⟩,⟨⟨(R u65 Z424 65),(R Z5756 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1507,(R Z6945 u64 64),Z1507,Z1507⟩,⟨(R u117 Z2748 117),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3878⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6150,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1834 4),(R Z7201 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2956 57),Z4490⟩,⟨⟨(R u68 Z1016 68),(R (R Z6500 u28 28) u31 31),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2145,(R (R Z7440 u28 28) u110 110),Z2145,Z2145⟩,Z3339,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5523,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1355,(R Z6823 u104 104),Z1355,Z1355⟩,⟨Z2585,(R (R Z7708 u28 28) u110 110),Z2585,Z2585⟩,Z3729⟩,⟨⟨Z523,Z5795,Z523,Z523⟩,⟨(R Z1601 u96 96),(R (R Z7005 u31 31) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u117 Z2787 117),Z4230⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6253,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u117 Z1907 117),(R (R Z7262 u31 31) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z3037 121),Z4590⟩,⟨⟨(R u22 Z1093 22),Z6549,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2212,(R Z7501 u28 28),Z2212,Z2212⟩,Z3417,Z5302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1102 22),Z6561,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2224,(R (R Z7518 u28 28) u110 110),Z2224,Z2224⟩,Z3488⟩,⟨⟨(R u65 Z212 65),Z5531,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1370,(R Z6831 u28 28),Z1370,Z1370⟩,⟨Z2611,(R (R (R Z7720 u28 28) u104 104) u111 111),Z2611,Z2611⟩,Z3738⟩,⟨⟨Z543,Z5826,Z543,Z543⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z7033 u64 64) u110 110),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,(R u120 Z2900 120),Z4250⟩,⟨⟨(R u65 Z845 65),Z6274,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R Z7271 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u60 Z3060 60),Z4619⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5374 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z6638 u110 110),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u112 Z2273 112),(R Z7633 u28 28),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3570⟩,⟨⟨(R u103 Z323 103),Z5575,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1441 u96 96),(R (R Z6873 u64 64) u104 104),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u60 Z2680 60),(R (R Z7755 u104 104) u110 110),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3789⟩,⟨⟨(R u68 Z589 68),(R Z5985 u28 28),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1736,Z7129,Z1736,Z1736⟩,(R u57 Z2929 57),Z4314⟩,⟨⟨Z940,(R Z6358 u28 28),Z940,Z940⟩,⟨(R Z1975 u110 110),(R Z7343 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3181 u64 64),Z4705⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5425,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1274 121),(R Z6710 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2354,(R Z7661 u104 104),Z2354,Z2354⟩,Z3619⟩,⟨⟨(R u68 Z371 68),Z5682,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,(R Z6923 u31 31),Z1487,Z1487⟩,⟨(R u53 Z2728 53),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3860⟩,⟨⟨(R u78 Z683 78),Z6054,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1802 103),Z7180,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2945 121),Z4402⟩,⟨⟨(R u4 Z986 4),(R Z6470 u104 104),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2095 57),(R Z7373 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3259 u119 119),Z5227⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5480,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1328,(R Z6787 u104 104),Z1328,Z1328⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7693 u28 28) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3691⟩,⟨⟨Z440,(R Z5766 u106 106),Z440,Z440⟩,⟨(R u22 Z1518 22),(R Z6981 u64 64),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u53 Z2758 53),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3883⟩,⟨⟨(R u15 Z710 15),Z6182,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1853 68),(R (R Z7239 u28 28) u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u60 (R u57 Z3000 57) 60),Z4509⟩,⟨⟨(R u53 Z1038 53),(R (R Z6519 u28 28) u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2157,(R (R Z7457 u31 31) u110 110),Z2157,Z2157⟩,Z3355,(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5330 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1153 u31 31),(R (R Z6578 u31 31) u104 104),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2236 u111 111),Z7523,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3506⟩,⟨⟨Z225,(R Z5549 u106 106),Z225,Z225⟩,⟨Z1375,(R (R Z6836 u28 28) u111 111),Z1375,Z1375⟩,⟨Z2634,(R (R (R Z7727 u28 28) u110 110) u111 111),Z2634,Z2634⟩,Z3749⟩,⟨⟨(R u4 Z548 4),Z5837,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z7049 u110 110),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,(R u120 (R (R Z2908 u104 104) u119 119) 120),(R Z4274 u106 106)⟩,⟨⟨(R u22 Z882 22),Z6302,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1935,(R (R Z7287 u110 110) u111 111),Z1935,Z1935⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4631⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5381 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u120 Z1218 120),(R Z6666 u104 104),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2299,(R (R Z7640 u28 28) u111 111),Z2299,Z2299⟩,Z3577⟩,⟨⟨(R u4 Z339 4),Z5586,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6890 u28 28),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u120 Z2698 120),(R (R Z7763 u110 110) u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3803⟩,⟨⟨(R u15 Z611 15),Z5998,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1761,(R Z7137 u31 31),Z1761,Z1761⟩,(R u121 Z2933 121),Z4338⟩,⟨⟨Z954,(R Z6386 u110 110),Z954,Z954⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R Z7350 u28 28) u111 111),(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,Z3206,Z4731⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5444 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1288,Z6738,Z1288,Z1288⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7672 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3635⟩,⟨⟨(R u1 Z389 1),Z5696,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,(R Z6929 u111 111),Z1498,Z1498⟩,⟨(R u53 Z2735 53),(R Z7811 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3866⟩,⟨⟨(R u78 Z690 78),(R Z6078 u104 104),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1815,(R Z7187 u64 64),Z1815,Z1815⟩,(R u60 (R u57 Z2949 57) 60),Z4420⟩,⟨⟨(R u68 Z1004 68),Z6486,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2125 121),Z7403,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u112 Z3293 112),Z5234⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5487,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1335,(R Z6797 u31 31),Z1335,Z1335⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7700 u28 28) u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩,⟨⟨(R u78 Z472 78),(R Z5778 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u78 Z1545 78),(R Z6987 u28 28),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 (R u22 Z2762 22) 53),Z4190⟩,⟨⟨(R u15 Z718 15),Z6202,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1864 68),(R (R Z7247 u28 28) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z3010 57),(R Z4554 u106 106)⟩,⟨⟨(R u117 Z1067 117),(R (R Z6531 u28 28) u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,(R Z7464 u110 110),Z2189,Z2189⟩,Z3373,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5339,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z6602,Z1163,Z1163⟩,⟨(R Z2241 u111 111),(R (R Z7533 u31 31) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3531⟩,⟨⟨(R u78 Z263 78),Z5554,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1388,(R Z6847 u64 64),Z1388,Z1388⟩,⟨(R Z2660 u119 119),(R (R Z7732 u28 28) u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3776⟩,⟨⟨(R u4 Z561 4),Z5868,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),(R Z7109 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2917 57),Z4294⟩,⟨⟨(R Z913 u86 86),(R Z6314 u31 31),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1945,(R Z7298 u31 31),Z1945,Z1945⟩,(R u57 (R u53 Z3123 53) 57),Z4644⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5392,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),(R Z6686 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,(R Z7651 u64 64),Z2320,Z2320⟩,Z3594⟩,⟨⟨(R u4 Z346 4),(R Z5667 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1470 u31 31),(R Z6908 u31 31),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2716 u124 124),(R Z7768 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3830⟩,⟨⟨(R u78 Z632 78),(R Z6014 u110 110),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,(R (R Z7142 u31 31) u111 111),Z1765,Z1765⟩,(R u121 Z2937 121),Z4366⟩,⟨⟨Z964,Z6418,Z964,Z964⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7358 u110 110),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,Z3211,Z5206⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5453,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1310 u28 28),Z6756,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u15 Z2420 15),(R Z7681 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3645⟩,⟨⟨(R u1 Z404 1),Z5707,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z6940 u104 104),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u117 Z2740 117),(R (R Z7827 u110 110) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3875⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6129,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1828 4),(R Z7196 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2953 57),Z4478⟩,⟨⟨(R u68 Z1012 68),(R Z6496 u28 28),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2137,(R Z7433 u64 64),Z2137,Z2137⟩,Z3319,Z5252⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5502,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1339,(R Z6818 u28 28),Z1339,Z1339⟩,⟨Z2576,(R (R (R Z7704 u28 28) u31 31) u64 64),Z2576,Z2576⟩,Z3719⟩,⟨⟨(R u15 Z505 15),Z5790,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1594,(R (R Z6991 u28 28) u64 64),Z1594,Z1594⟩,(R u120 (R u117 Z2782 117) 120),(R Z4214 u106 106)⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z6234,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z7259 u31 31) u104 104),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z3014 57),(R Z4582 u106 106)⟩,⟨⟨(R u22 Z1088 22),Z6541,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2198,(R (R Z7483 u110 110) u111 111),Z2198,Z2198⟩,Z3384,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1178 u119 119),(R Z6618 u111 111),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u60 Z2252 60),(R (R Z7561 u110 110) u111 111),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3563⟩,⟨⟨(R u15 Z289 15),Z5561,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1392,(R (R Z6853 u31 31) u111 111),Z1392,Z1392⟩,⟨Z2666,Z7743,Z2666,Z2666⟩,Z3783⟩,⟨⟨(R u68 Z580 68),Z5962,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R Z7120 u28 28),Z1712,Z1712⟩,(R u57 Z2922 57),Z4309⟩,⟨⟨Z917,(R Z6334 u110 110),Z917,Z917⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7304 u111 111),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 (R u117 Z3149 117) 121),Z4687⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5410,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1265 121),(R (R Z6698 u64 64) u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7656 u31 31) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3614⟩,⟨⟨(R u4 Z353 4),Z5674,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1475,(R Z6914 u111 111),Z1475,Z1475⟩,⟨(R u53 Z2724 53),(R (R (R Z7784 u31 31) u104 104) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3841⟩,⟨⟨(R Z651 u79 79),Z6030,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1790 u39 39),(R (R Z7169 u64 64) u110 110),(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u121 Z2941 121),(R Z4382 u106 106)⟩,⟨⟨(R u4 Z973 4),Z6453,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7365 u31 31),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R (R Z3235 u31 31) u64 64),Z5220⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5472 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1316,(R Z6775 u110 110),Z1316,Z1316⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z7688 u28 28) u31 31),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3671⟩,⟨⟨(R u65 Z427 65),(R Z5759 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u22 Z1509 22),(R Z6948 u28 28),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u117 Z2750 117),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3879⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6154 u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1836 4),(R Z7216 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2977 121),Z4494⟩,⟨⟨Z1018,(R Z6502 u28 28),Z1018,Z1018⟩,⟨Z2147,(R (R Z7441 u28 28) u111 111),Z2147,Z2147⟩,Z3341,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5524,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6825 u110 110),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2602,(R (R Z7709 u28 28) u111 111),Z2602,Z2602⟩,Z3732⟩,⟨⟨Z529,Z5805,Z529,Z529⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z7006 u31 31) u111 111),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2817 53),Z4234⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6254,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z7264 u31 31) u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z3038 121),Z4591⟩,⟨⟨(R u22 Z1097 22),Z6550,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2215,(R Z7503 u31 31),Z2215,Z2215⟩,Z3420,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5325,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z6562,Z1129,Z1129⟩,⟨Z2225,(R (R Z7519 u28 28) u111 111),Z2225,Z2225⟩,Z3498⟩,⟨⟨(R u65 Z213 65),(R Z5543 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1372,(R (R Z6833 u28 28) u104 104),Z1372,Z1372⟩,⟨Z2613,(R (R (R Z7722 u28 28) u64 64) u104 104),Z2613,Z2613⟩,Z3739⟩,⟨⟨(R Z544 u79 79),Z5827,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z7035 u64 64) u111 111),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,(R u120 Z2903 120),Z4254⟩,⟨⟨Z859,(R Z6278 u110 110),Z859,Z859⟩,⟨Z1924,(R (R Z7279 u104 104) u110 110),Z1924,Z1924⟩,(R (R u60 Z3073 60) u64 64),Z4626⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5376 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z6654 u104 104),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u112 Z2275 112),(R (R Z7634 u28 28) u31 31),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3572⟩,⟨⟨(R Z328 u79 79),Z5576,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z6878 u110 110) u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u60 Z2681 60),(R (R Z7758 u64 64) u104 104),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3797⟩,⟨⟨(R u68 Z590 68),(R Z5986 u28 28),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1744,Z7132,Z1744,Z1744⟩,(R u121 Z2930 121),Z4322⟩,⟨⟨Z941,Z6361,Z941,Z941⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7344 u28 28) u31 31),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3182 u64 64),Z4706⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5426,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1276 121),(R Z6720 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2356,(R Z7663 u110 110),Z2356,Z2356⟩,Z3620⟩,⟨⟨(R u68 Z372 68),Z5685,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1495,Z6924,Z1495,Z1495⟩,⟨(R u53 Z2729 53),(R (R (R Z7795 u31 31) u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3861⟩,⟨⟨(R u78 Z684 78),Z6061,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u103 Z1803 103),(R Z7182 u104 104),(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2946,Z4404⟩,⟨⟨(R u4 Z989 4),Z6474,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2099 57),(R (R Z7384 u104 104) u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3261 u111 111) u119 119),Z5229⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5482,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1329,(R Z6789 u110 110),Z1329,Z1329⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7694 u28 28) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3692⟩,⟨⟨Z456,(R Z5767 u106 106),Z456,Z456⟩,⟨(R u78 Z1532 78),(R Z6982 u28 28),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2759 53),Z3884⟩,⟨⟨(R u15 Z712 15),Z6186,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1854 68),(R (R Z7242 u28 28) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u60 (R u57 Z3001 57) 60),Z4510⟩,⟨⟨(R u117 Z1062 117),(R Z6526 u28 28),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2159,(R (R Z7458 u31 31) u111 111),Z2159,Z2159⟩,Z3357,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5332,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R (R Z6586 u31 31) u110 110),Z1158,Z1158⟩,⟨(R Z2237 u111 111),(R Z7525 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3527⟩,⟨⟨Z228,(R Z5550 u106 106),Z228,Z228⟩,⟨Z1377,(R (R Z6838 u28 28) u64 64),Z1377,Z1377⟩,⟨Z2635,(R (R (R Z7729 u28 28) u64 64) u110 110),Z2635,Z2635⟩,Z3756⟩,⟨⟨(R u4 Z551 4),Z5855,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),(R Z7059 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R (R Z2909 u104 104) u119 119) 120),Z4278⟩,⟨⟨Z888,(R Z6306 u28 28),Z888,Z888⟩,⟨Z1937,(R (R Z7289 u64 64) u110 110),Z1937,Z1937⟩,(R u57 (R u53 Z3110 53) 57),Z4641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5382,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z6670 u64 64) u104 104),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2316,(R (R Z7642 u28 28) u64 64),Z2316,Z2316⟩,Z3589⟩,⟨⟨(R u4 Z340 4),(R Z5663 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6901,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u120 Z2699 120),(R Z7764 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3805⟩,⟨⟨(R u15 Z613 15),Z6002,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1762 u106 106),(R (R Z7139 u31 31) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2934 121),Z4346⟩,⟨⟨Z956,Z6394,Z956,Z956⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z7351 u28 28),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R Z3207 u110 110),Z4732⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5445,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1296,(R Z6745 u111 111),Z1296,Z1296⟩,⟨Z2413,(R (R Z7674 u104 104) u110 110),Z2413,Z2413⟩,Z3641⟩,⟨⟨(R u1 Z392 1),Z5697,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z6935 u28 28),Z1499,Z1499⟩,⟨(R u53 Z2736 53),(R (R Z7812 u110 110) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3868⟩,⟨⟨(R u78 Z692 78),(R Z6086 u110 110),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1818,(R Z7191 u28 28),Z1818,Z1818⟩,(R u60 (R u57 Z2950 57) 60),(R Z4473 u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z6492 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2126 121),(R Z7407 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u120 (R u112 Z3298 112) 120),(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5497,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1336,Z6798,Z1336,Z1336⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7701 u28 28) u31 31) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3710⟩,⟨⟨(R u78 Z478 78),(R Z5781 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6988 u28 28) u110 110),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u53 (R u22 Z2763 22) 53),Z4194⟩,⟨⟨(R u15 Z720 15),(R Z6210 u104 104),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1871,(R Z7248 u31 31),Z1871,Z1871⟩,(R u57 Z3011 57),(R Z4558 u106 106)⟩,⟨⟨(R u117 Z1069 117),(R Z6533 u31 31),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2193,(R Z7467 u64 64),Z2193,Z2193⟩,Z3375,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5353 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R Z6606 u104 104),Z1169,Z1169⟩,⟨Z2242,(R (R Z7535 u31 31) u110 110),Z2242,Z2242⟩,Z3534⟩,⟨⟨(R u78 Z269 78),Z5557,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1389,(R Z6848 u31 31),Z1389,Z1389⟩,⟨(R Z2661 u119 119),(R (R Z7737 u31 31) u110 110),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3778⟩,⟨⟨(R u4 Z564 4),Z5914,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1694 65),(R Z7117 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2918 57),Z4305⟩,⟨⟨Z914,Z6318,Z914,Z914⟩,⟨Z1949,Z7299,Z1949,Z1949⟩,(R u121 (R u117 Z3136 117) 121),Z4646⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5395,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),(R (R Z6690 u110 110) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2321,(R Z7652 u31 31),Z2321,Z2321⟩,Z3595⟩,⟨⟨(R u4 Z347 4),(R Z5670 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1471 u31 31),Z6909,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u53 Z2721 53),(R Z7771 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩,⟨⟨(R u78 Z633 78),(R Z6018 u111 111),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1787 u39 39),(R Z7149 u111 111),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u121 Z2938 121),Z4373⟩,⟨⟨Z966,Z6422,Z966,Z966⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z7361 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R Z3232 u64 64),Z5207⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5465 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1311 u28 28),(R Z6758 u104 104),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u112 Z2499 112),(R (R Z7682 u110 110) u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),(R Z5753 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1504 32),(R Z6942 u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z2741 117),(R (R (R Z7837 u104 104) u110 110) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3876⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6138,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1831 4),(R Z7198 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2954 57),Z4480⟩,⟨⟨(R u68 Z1013 68),(R (R Z6497 u28 28) u31 31),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2138,(R (R Z7435 u28 28) u31 31),Z2138,Z2138⟩,Z3331,Z5256⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5508,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1340,(R Z6820 u31 31),Z1340,Z1340⟩,⟨Z2581,(R (R Z7706 u28 28) u104 104),Z2581,Z2581⟩,Z3725⟩,⟨⟨(R u15 Z512 15),Z5791,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1597,(R Z6997 u110 110),Z1597,Z1597⟩,(R u117 Z2784 117),Z4218⟩,⟨⟨Z758,Z6246,Z758,Z758⟩,⟨(R u117 Z1903 117),(R Z7260 u31 31),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3015 57),(R Z4586 u106 106)⟩,⟨⟨(R u22 Z1090 22),(R Z6545 u104 104),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2207,(R (R Z7485 u64 64) u110 110),Z2207,Z2207⟩,Z3413,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5358,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1179 u119 119),Z6622,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u60 Z2256 60),(R Z7574 u110 110),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3564⟩,⟨⟨(R Z304 u39 39),Z5564,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1393,(R Z6860 u111 111),Z1393,Z1393⟩,⟨(R u60 Z2668 60),(R Z7744 u110 110),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3784⟩,⟨⟨(R u68 Z581 68),Z5966,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1729,(R Z7123 u28 28),Z1729,Z1729⟩,(R u57 Z2926 57),Z4310⟩,⟨⟨Z930,Z6342,Z930,Z930⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7332 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3158,Z4690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5417,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1268 121),(R Z6702 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2346 u110 110),(R (R Z7657 u31 31) u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3615⟩,⟨⟨(R u68 Z361 68),Z5675,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1476,(R Z6916 u64 64),Z1476,Z1476⟩,⟨(R u53 Z2725 53),(R (R Z7787 u31 31) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3854⟩,⟨⟨(R u78 Z679 78),Z6034,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u103 Z1792 103),Z7173,(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u121 Z2942 121),Z4386⟩,⟨⟨(R u4 Z976 4),Z6454,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2083,(R (R Z7366 u31 31) u110 110),Z2083,Z2083⟩,(R Z3237 u31 31),Z5223⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5473,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1317,(R Z6782 u28 28),Z1317,Z1317⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z7689 u28 28),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,Z3675⟩,⟨⟨(R u65 Z428 65),(R Z5760 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z6960 u28 28),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u117 Z2751 117),(R (R Z7843 u110 110) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩,⟨⟨(R u15 Z706 15),Z6162,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),(R Z7227 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2979 121),Z4505⟩,⟨⟨Z1023,(R (R Z6510 u28 28) u104 104),Z1023,Z1023⟩,⟨Z2149,(R (R Z7443 u28 28) u64 64),Z2149,Z2149⟩,Z3351,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5526,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6828 u64 64),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2607,(R (R Z7711 u28 28) u64 64),Z2607,Z2607⟩,Z3733⟩,⟨⟨Z535,Z5806,Z535,Z535⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7015 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2819 53),Z4245⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6260 u31 31),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7266 u104 104),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z3039 121),Z4598⟩,⟨⟨(R u22 Z1098 22),(R Z6553 u110 110),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2217,(R Z7511 u64 64),Z2217,Z2217⟩,Z3424,Z5306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24470 ok24470)
