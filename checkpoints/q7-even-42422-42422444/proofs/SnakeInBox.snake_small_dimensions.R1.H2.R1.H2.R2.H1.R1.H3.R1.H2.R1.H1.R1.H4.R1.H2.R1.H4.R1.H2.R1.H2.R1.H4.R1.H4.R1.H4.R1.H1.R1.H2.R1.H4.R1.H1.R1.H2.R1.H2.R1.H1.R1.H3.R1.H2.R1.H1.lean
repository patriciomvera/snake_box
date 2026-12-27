import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s33858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 8486313007608072929308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532298) (lf 1080987069562355788) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175177933) (lf 7010438369321756573716) (lf 16175177933) (lf 16175177933))) (node (node (lf 352267) (lf 12080021515) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 12080463924) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 1130480481410842632) (lf 132505178579089) (lf 132505178579089)) (node (lf 958565) (lf 8781505956480817807402) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 810742498040643628) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 1130514567479771162) (lf 136904298930389) (lf 136904298930389)) (lf 3227907)) (node (node (lf 85772310036618) (lf 123157382332440) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161633475) (lf 1026943872423198772) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 1103512765488545886) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391803))) (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 837755299711893532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 1080987070099226708) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235982) (lf 8781587009179482718228) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155862660497424) (lf 125356808634426) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 46731190542357) (lf 117657073172566) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399003) (lf 918828889097732140) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558297153620230170) (lf 1130511269750145062) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3244301)) (node (node (lf 14832345237) (lf 123157785034776) (lf 14832345237) (lf 14832345237)) (node (lf 15369543813) (lf 8486340043499488362550) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 6272631650169745866760) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 98965375057944) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1026943870812586012) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 1026938369899003990) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 7453250300183650320406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647179) (lf 918828887084204043) (lf 647179) (lf 647179)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 1130485979774369812) (lf 65427317907527) (lf 65427317907527)) (lf 958525)) (node (node (lf 7822230220957683957892) (lf 918820090991050776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 9150620983040286703660) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 1130507971886301232) (lf 778327) (lf 778327)) (lf 3244315)) (node (node (lf 2886000675) (lf 15033253912) (lf 2886000675) (lf 2886000675)) (node (lf 15503909063) (lf 9150548930943806783542) (lf 15503909063) (lf 15503909063)) (node (lf 1892581) (lf 6272559594774731063308) (lf 1892581) (lf 1892581)) (lf 3359063))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1080989262411546724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 6272631660065350516762) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 963869285632622644) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 15301689444) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 1130500273559961622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986733119)) (node (node (lf 1677910025) (lf 15301640216) (lf 1677910025) (lf 1677910025)) (node (lf 1564849) (lf 1008918478797242420) (lf 1564849) (lf 1564849)) (node (lf 15101305041) (lf 1130517868833275972) (lf 15101305041) (lf 15101305041)) (lf 3260715)) (node (node (lf 10773348923200854310916) (lf 131951865233436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613961) (lf 123157785428026) (lf 1613961) (lf 1613961)) (node (lf 13355938164705535475754) (lf 7231799293808627335180) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3359079)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 6863008536317934354460) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 6493992585651732906004) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 12483354682) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 112162400469046) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 1130493675550572552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007269) (lf 8781650096957661364312) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 112157300195339) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 7822239236948668891180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376104019) (lf 1130534358689366042) (lf 6376104019) (lf 6376104019)) (lf 3350935)) (node (node (lf 1286173) (lf 1080962874132037656) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 1117015864970772532) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 6272523563778688778248) (lf 15906676933) (lf 15906676933)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 102815948431523) (lf 1008918477186629660) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 8855464092651374805076) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317645164718) (lf 6125012669280108625942) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 136351925076026) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726246480931749908) (lf 1130488178260787212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130743)) (node (node (lf 83418980732527781374738436) (lf 131956428636171) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 1008922876306948140) (lf 34638576115739) (lf 34638576115739)) (node (lf 761885) (lf 1130522264866586662) (lf 761885) (lf 761885)) (lf 3260687)) (node (node (lf 6375596059) (lf 112157300195352) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1008918478931460150) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 7453367386077380771848) (lf 16577781927) (lf 16577781927)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 117657073008664) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 1117015863360159772) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 1117010363385987158) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107209818288) (lf 7969849206241004863510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647215) (lf 123156845395979) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 15034138710) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 1130496974890811412) (lf 119311441748119) (lf 119311441748119)) (lf 2105595)) (node (node (lf 84022336846697872777953286) (lf 1035913683047514136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074909) (lf 6863008549512073887796) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340878) (lf 1130517867491098672) (lf 123160269340878) (lf 123160269340878)) (lf 3490077)) (node (node (lf 6644129827) (lf 126450951569432) (lf 6644129827) (lf 6644129827)) (node (lf 14564253893) (lf 1080987068085960758) (lf 14564253893) (lf 14564253893)) (node (lf 16712081637) (lf 7305577262904345001996) (lf 16712081637) (lf 16712081637)) (lf 3440987))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 126455380754476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716465226540220432) (lf 1117019159479009382) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 7010528444612839030810) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130517865746268182) (lf 1777753) (lf 1777753)) (lf 210014640521278)) (node (node (lf 48929945329673) (lf 16643981336) (lf 48929945329673) (lf 48929945329673)) (node (lf 17181425840) (lf 8855355988668131672116) (lf 17181425840) (lf 17181425840)) (node (lf 6913040483) (lf 1130517868967493702) (lf 6913040483) (lf 6913040483)) (lf 3506477)) (node (node (lf 99517413499013) (lf 6862963500321660567580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777801) (lf 1035930175990972474) (lf 1777801) (lf 1777801)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 8486322014807327686684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 1117004865827848268) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 8191093040436098662420) (lf 7584211051) (lf 7584211051))) (node (node (lf 24740957921293) (lf 13691347020) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (node (lf 712787) (lf 1130507969201946632) (lf 712787) (lf 712787)) (lf 991351)) (node (node (lf 10403111059) (lf 123159530078219) (lf 10403111059) (lf 10403111059)) (node (lf 3691421721) (lf 9150404810258172526636) (lf 3691421721) (lf 3691421721)) (node (lf 6376022091) (lf 1130507971080994852) (lf 6376022091) (lf 6376022091)) (lf 3178761)) (node (node (lf 10478164998020038606860) (lf 954863182198259736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295802051) (lf 9150611980239078457396) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 837765199746654346) (lf 1008922875233206300) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898132620) (lf 1080980466318524500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980976582794) (lf 868363) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1130500272888872972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1117028512710705334)) (node (node (lf 99516339626117) (lf 1080989262411497483) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455803985946) (lf 9150548925446248644652) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 1286289) (lf 1035944469373550616) (lf 1286289) (lf 1286289)) (node (lf 12027736546106338197510) (lf 8855355989767643299894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 8191291192222633558024) (lf 127008828350631) (lf 127008828350631)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 9329000472) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8855473069064303984668) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1117018066946818148) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7674728322658879438870) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 94565113888779) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 131955757547606) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1130514567077117972) (lf 135804250415255) (lf 135804250415255)) (lf 2105581)) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341815) (lf 819754095341912116) (lf 4228341815) (lf 4228341815)) (node (lf 14967029966) (lf 1130512370872401982) (lf 14967029966) (lf 14967029966)) (lf 3211559)) (node (node (lf 15235063971) (lf 98966515908636) (lf 15235063971) (lf 15235063971)) (node (lf 1712327) (lf 9150620988537844842550) (lf 1712327) (lf 1712327)) (node (lf 136355549855972) (lf 8191020978444014092300) (lf 136355549855972) (lf 136355549855972)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 1080949679992307723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 137999045009434) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056403) (lf 8781623041275036631066) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 837769595577647158) (lf 1187981) (lf 1187981)) (node (lf 34638307680295) (lf 136355548954736) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1130493676758532122) (lf 66526426865689) (lf 66526426865689)) (lf 2105593)) (node (node (lf 2080612379) (lf 963864884028997656) (lf 2080612379) (lf 2080612379)) (node (lf 5570601027) (lf 954862084163272756) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1130522267282505802) (lf 15369789635) (lf 15369789635)) (lf 3244337)) (node (node (lf 810742502000967812) (lf 774704904928591900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7181279307) (lf 954875278302806092) (lf 7181279307) (lf 7181279307)) (node (lf 7315742765) (lf 7453178237092054122508) (lf 7315742765) (lf 7315742765)) (lf 3539307)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 7896044218846057807900) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 8855401042256591503444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960527) (lf 7453367392674450538516) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 14362402902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1103500665089097736) (lf 14295916691) (lf 14295916691)) (lf 974951)) (node (node (lf 14161240211) (lf 1080980468130512980) (lf 14161240211) (lf 14161240211)) (node (lf 171527438237720) (lf 9150422824656682041388) (lf 171527438237720) (lf 171527438237720)) (node (lf 1558297154291384394) (lf 1130534359360454692) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3293449)) (node (node (lf 10537361549) (lf 100062672109592) (lf 10537361549) (lf 10537361549)) (node (lf 14295867589) (lf 1080962874132480052) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219142) (lf 8781316786604770230280) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178821))) (node (node (node (lf 872488965) (lf 85771235328024) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8855392004271011168284) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1035951073959657558) (lf 5436465227) (lf 5436465227)) (node (lf 16175194349) (lf 8191102048734865047574) (lf 16175194349) (lf 16175194349))) (node (node (lf 385041) (lf 16107266160) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 136353133035596) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 1130517865075179532) (lf 52232775721031) (lf 52232775721031)) (lf 16712130777)) (node (node (lf 810733704834072708) (lf 10469212184) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 1117015864433901612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832803997) (lf 1130517867088445482) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 15033663632) (lf 123159664312344) (lf 15033663632) (lf 15033663632)) (node (lf 13893165251) (lf 954863183674900534) (lf 13893165251) (lf 13893165251)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 10470121500) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 98967589650476) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 131956428636266) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 8781559988681230073878) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 837768496066019380) (lf 1433735) (lf 1433735)) (node (lf 4094074917) (lf 1835114) (lf 4094074917) (lf 4094074917)) (node (lf 135804653068487) (lf 1130488178931875862) (lf 135804653068487) (lf 135804653068487)) (lf 1941725)) (node (node (lf 963870385950048390) (lf 13690830872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325111) (lf 8486340042399976734772) (lf 12819325111) (lf 12819325111)) (node (lf 15101321433) (lf 1130525565012131902) (lf 15101321433) (lf 15101321433)) (lf 3326247)) (node (node (lf 12013887651) (lf 117658213859356) (lf 12013887651) (lf 12013887651)) (node (lf 1630345) (lf 7896161328929044070458) (lf 1630345) (lf 1630345)) (node (lf 61030076801099) (lf 6124994649384040972300) (lf 61030076801099) (lf 61030076801099)) (lf 3424613))) (node (node (node (lf 79174032212100) (lf 11543830572) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 138001460928574) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 918836587893719098) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 7822230229749414133804) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 1130500273828397082) (lf 15101272279) (lf 15101272279)) (lf 3162371)) (node (node (lf 3959676955) (lf 1080958476085461016) (lf 3959676955) (lf 3959676955)) (node (lf 13624713411) (lf 8412679166894570913844) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130525566220091472) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 7527082315773431414812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 963882477557563468) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 7231862344203410636812) (lf 7315693645) (lf 7315693645)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 810733701947621404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112163810721930) (lf 1117015866581385292) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175177901) (lf 7453160227091591118868) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 12080734260) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (node (lf 16175079633) (lf 1130484879457419272) (lf 16175079633) (lf 16175079633)) (node (lf 958549) (lf 8781560015069509140550) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 123158993657932) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1130517866014703642) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 102265051635850) (lf 1026919677798285336) (lf 102265051635850) (lf 102265051635850)) (node (lf 15235375299) (lf 1035951071677956148) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 1130534363252768862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955))) (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1117015867118256212) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 8781623037976501747732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293049477) (lf 15301640203) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 1080981567642140758) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487963) (lf 8855355984270085161004) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 990878240020267148) (lf 102261695397912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 837769593363054646) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 100064886702104) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1035951070067343388) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8855464093750886432854) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 8191147084731138834454) (lf 16175177905) (lf 16175177905))) (node (node (lf 253959) (lf 954857688331354156) (lf 253959) (lf 253959)) (node (lf 12550840499) (lf 14227947604) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130488178797658132) (lf 52232641372183) (lf 52232641372183)) (lf 892989)) (node (node (lf 954862087519248516) (lf 954848888546885656) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094124077) (lf 1080958476085968940) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 1130511270421233712) (lf 778319) (lf 778319)) (lf 3293467)) (node (node (lf 3422871587) (lf 131956428636184) (lf 3422871587) (lf 3422871587)) (node (lf 127008023109831) (lf 1026943872557416502) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081639) (lf 6493920523659648335884) (lf 16712081639) (lf 16712081639)) (lf 3490135))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 7453223280784909303834) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 123157383012404) (lf 1140957193) (lf 1140957193)) (node (lf 134152566751380) (lf 131956697071716) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076770979996205891734) (lf 1130507970141470742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7449862207)) (node (node (lf 48929945346057) (lf 15435874328) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248542897) (lf 8412634130898297126964) (lf 17248542897) (lf 17248542897)) (node (lf 17248821457) (lf 1130525565414785092) (lf 17248821457) (lf 17248821457)) (lf 3309867)) (node (node (lf 99517413499043) (lf 136349911810076) (lf 99517413499043) (lf 99517413499043)) (node (lf 1777873) (lf 1117015865373425722) (lf 1777873) (lf 1777873)) (node (lf 13355938164705535279146) (lf 7453160222693544607756) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3424615)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 7527091322972686172188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 1035940071595622476) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994217999302828) (lf 7231862348601457147924) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1663115) (lf 12483387450) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (lf 2007253)) (node (node (lf 10403094675) (lf 112159515033676) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1008906383632285740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376104011) (lf 1130494776941264932) (lf 6376104011) (lf 6376104011)) (lf 3449251)) (node (node (lf 15944730714125) (lf 1116991671687872536) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 8486529193584326639668) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676901) (lf 6493884492663606050824) (lf 15906676901) (lf 15906676901)) (lf 3309885))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 102816082649251) (lf 918820093004709916) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 9150611997831264501844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 6272586621870053474326) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 1130493675819008012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781975)) (node (node (lf 99516339626131) (lf 136354475212811) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 1130525563401519142) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 4228112407) (lf 1080976068271767576) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 8412634131997808754742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 15033524248) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 1026906484061798428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 1035953273654001764) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 8191210135125922136086) (lf 974965) (lf 974965))) (node (node (lf 81605370723245044590002182) (lf 123156846174252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 125358687682646) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 1130500273425743892) (lf 122610110881991) (lf 122610110881991)) (lf 2056429)) (node (node (lf 84023517438318590189256710) (lf 85769020735512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 1008906384169156660) (lf 4094009373) (lf 4094009373)) (node (lf 15034212566) (lf 1130522265537675312) (lf 15034212566) (lf 15034212566)) (lf 3522845)) (node (node (lf 11208532131) (lf 136347495776280) (lf 11208532131) (lf 11208532131)) (node (lf 1630405) (lf 1117015865104990262) (lf 1630405) (lf 1630405)) (node (lf 1974501) (lf 7453151215494289850380) (lf 1974501) (lf 1974501)) (lf 3473755))) (node (node (node (lf 1630343) (lf 1026906483658555403) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 11543593004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 9150666050922397696102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 7453250302382673575962) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 98963160465419) (lf 5435957257) (lf 5435957257)) (node (lf 4228309031) (lf 136354877866086) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 1130522263792844822) (lf 66526426882133) (lf 66526426882133)) (lf 1720439936224313406)) (node (node (lf 5972893717) (lf 810742494416699416) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1008922876843819060) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130525565549002822) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882010476680) (lf 8855473085556978401338) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584194667) (lf 6272586616372495335436) (lf 7584194667) (lf 7584194667)) (lf 3441003)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 819740901202378780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1008923978502946900) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 8781388850795878055956) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957888517) (lf 14228185172) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (node (lf 679955) (lf 1130512367248523272) (lf 679955) (lf 679955)) (lf 8121147495)) (node (node (lf 12013723795) (lf 123159530528852) (lf 12013723795) (lf 12013723795)) (node (lf 8120623157) (lf 1008908582655574060) (lf 8120623157) (lf 8120623157)) (node (lf 6376022043) (lf 1130512369127571492) (lf 6376022043) (lf 6376022043)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 963870381587218456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369543875) (lf 1035926877456089140) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 8412670146501176623132) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 1117009263874359380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171728) (lf 8191093041535610290198) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7527046286980775231620) (lf 1138794) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 126457528238156) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130507969470382092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 117108525670533) (lf 1080989264223535204) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584825526706189451290) (lf 1026943871886327852) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 15100780689) (lf 116555346771992) (lf 15100780689) (lf 15100780689)) (node (lf 12027736550504384708614) (lf 7896161326730020814902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 8191327221019652587528) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 131950455947288) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1080949679992946716) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 126458870448230) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7969885235038023893014) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 94567328989228) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1130517865612050452) (lf 122609976631495) (lf 122609976631495)) (lf 2105565)) (node (node (lf 118209782145171) (lf 12080021528) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341791) (lf 7822257255745224917044) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212113) (lf 1130514569895690302) (lf 123710025212113) (lf 123710025212113)) (lf 3227943)) (node (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 14027382921) (lf 1080963973644107830) (lf 14027382921) (lf 14027382921)) (node (lf 61030211084363) (lf 8781316788803793485836) (lf 61030211084363) (lf 61030211084363)) (lf 3514795))) (node (node (node (lf 1188959098322862084) (lf 1080949681804935196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 137999716098084) (lf 15101206735) (lf 15101206735)) (node (lf 2056371) (lf 8781650062872800903194) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 6715425585324827770924) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 1130494776270176282) (lf 123709622509781) (lf 123709622509781)) (lf 17248952545)) (node (node (lf 1946378259) (lf 123156845395992) (lf 1946378259) (lf 1946378259)) (node (lf 5033746499) (lf 8855392017465150701620) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130525565817438282) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 1026919682631049378) (lf 8855211860285916020764) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7181295691) (lf 8855392030659290234956) (lf 7181295691) (lf 7181295691)) (node (lf 7584194661) (lf 7674539165976971395084) (lf 7584194661) (lf 7584194661)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 32438747488291) (lf 1008908581581832220) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724082885) (lf 1026943874570682452) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 7674728321559367811092) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 14362001419) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 116560715481146) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1130522262853320712) (lf 14430134467) (lf 14430134467)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 123159664746582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171531867439128) (lf 1008918478260371500) (lf 171531867439128) (lf 171531867439128)) (node (lf 1558297154291384346) (lf 1130496976098770982) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 3326217)) (node (node (lf 14832345243) (lf 1116992771199516696) (lf 14832345243) (lf 14832345243)) (node (lf 15369609413) (lf 1116991671688314932) (lf 15369609413) (lf 15369609413)) (node (lf 13208400242012121219110) (lf 7010438362724686807048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 1105944) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 9150539909450900865052) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 123159664476246) (lf 5436465223) (lf 5436465223)) (node (lf 17248952559) (lf 8781397859094644441110) (lf 17248952559) (lf 17248952559))) (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1103500665357533196) (lf 52232775720983) (lf 52232775720983)) (lf 17249018073)) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 1026915280154820652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (lf 3293463)) (node (node (lf 1335331) (lf 1035945568885194776) (lf 1335331) (lf 1335331)) (node (lf 14430036163) (lf 9150539923744552026166) (lf 14430036163) (lf 14430036163)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 774704900767711243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 136354475212906) (lf 14966972615) (lf 14966972615)) (node (lf 13651122103079349665842) (lf 8191327228716233981974) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 954862082686615559) (lf 1695879) (lf 1695879)) (node (lf 4094074901) (lf 16107962480) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 1130493676490096662) (lf 122609976533143) (lf 122609976533143)) (lf 1153058959936815324)) (node (node (lf 117659959222406) (lf 14227767320) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819325103) (lf 837768493851426868) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490641) (lf 1130534361105285182) (lf 141302345490641) (lf 141302345490641)) (lf 3162411)) (node (node (lf 15235113123) (lf 15033663516) (lf 15235113123) (lf 15235113123)) (node (lf 1712325) (lf 1008922877246472250) (lf 1712325) (lf 1712325)) (node (lf 61030076604459) (lf 6272568601973985820684) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 1138699) (lf 11543085067) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 15033860148) (lf 4228243499) (lf 4228243499)) (node (lf 16174948557) (lf 138001997799494) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056518695862450) (lf 8191210143922015158310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 1035930177937129530) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1008905284120641580) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (lf 3187075)) (node (node (lf 3959644179) (lf 1116987273641295896) (lf 3959644179) (lf 3959644179)) (node (lf 14161584323) (lf 963869283418030132) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 1026919682631049348) (lf 7822230220953321111580) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263389532354) (lf 8855401037858544992332) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693613) (lf 7453223273088327909388) (lf 7315693613) (lf 7315693613)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8855247889082935050268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 1026932872340865100) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676941) (lf 7969669061156398088212) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 1130485978969063432) (lf 15101206673) (lf 15101206673)) (node (lf 958517) (lf 8781587038866296668234) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 1026932874287022156) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 9150395803058917769260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 1130522264061280282) (lf 16711950553) (lf 16711950553)) (lf 3260675)) (node (node (lf 837755303000948874) (lf 1035926877187244056) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8338874188302428700867) (lf 123157382774836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382180388) (lf 5460866824533992112136) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473723))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 9150422815860589019164) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849485) (lf 8486529211176512684116) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080995317645164718) (lf 8781650059574266019860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479093893) (lf 15301959780) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 12483117114) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632900) (lf 1130484879725854732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130791)) (node (node (lf 46732801187861) (lf 125359358771211) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064422427) (lf 9150503889449974857772) (lf 33539064422427) (lf 33539064422427)) (node (lf 761941) (lf 1130514568285077542) (lf 761941) (lf 761941)) (lf 3211535)) (node (node (lf 2080595991) (lf 123158993141784) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 6494019600652427411464) (lf 16040911015) (lf 16040911015)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 102263909990424) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898317) (lf 123155772162076) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 17248952497) (lf 7231979443291280621590) (lf 17248952497) (lf 17248952497))) (node (node (lf 385055) (lf 963864887586111532) (lf 385055) (lf 385055)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1130493676355878932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 761917)) (node (node (lf 30238650343447) (lf 123155771523096) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 1116987273641803820) (lf 4094124061) (lf 4094124061)) (node (lf 778271) (lf 1130512369932877872) (lf 778271) (lf 778271)) (lf 3375389)) (node (node (lf 6644097059) (lf 136354475212824) (lf 6644097059) (lf 6644097059)) (node (lf 8486466157489704943750) (lf 1035951071812173878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974503) (lf 7010429357724455305228) (lf 1974503) (lf 1974503)) (lf 3359067))) (node (node (node (lf 1122439) (lf 837755296490422283) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 15033794604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 9150666049822886068324) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 6272640667264605274138) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 123157382332427) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 136354743648356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 1130512368188047382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210014640652382)) (node (node (lf 5972893719) (lf 868376) (lf 5972893719) (lf 5972893719)) (node (lf 2105535) (lf 8486421107193269551156) (lf 2105535) (lf 2105535)) (node (lf 9445746397716005191888) (lf 1130534361507938372) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375405)) (node (node (lf 125905692565667) (lf 6641602571436743295004) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335753) (lf 1026922976736215098) (lf 14564335753) (lf 14564335753)) (node (lf 13355929156955920744490) (lf 7674521151578461880332) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 7822239228152575868956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 8855473095452583051340) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7305649324896429572116) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 13691314252) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1130496974085505032) (lf 5839167571) (lf 5839167571)) (lf 2007221)) (node (node (lf 12013707411) (lf 1080976069815566412) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 8486322023603420708908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376103963) (lf 1130496975964553252) (lf 6376103963) (lf 6376103963)) (lf 3482023)) (node (node (lf 33537051025429) (lf 837769590141796376) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953868503918561476612) (lf 1026919678201331764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369543845) (lf 7231754255613330292744) (lf 15369543845) (lf 15369543845)) (lf 3162431))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8855355975473992138780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 1035944469642133588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 8191048005539336503318) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 868359) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 1130494775330652172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 125351439925259) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051498) (lf 1008923975818592300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (lf 3326223)) (node (node (lf 6375596055) (lf 123159530078232) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7674755336560062316552) (lf 131407143526599) (lf 131407143526599)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 125353386082328) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 8855464061865049227292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448523) (lf 125359358820452) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 8781505945485701529622) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 126458199326806) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1130507970007253012) (lf 122610110881943) (lf 122610110881943)) (lf 2056413)) (node (node (lf 84023517546404981246148614) (lf 1080949679992307736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11658617006051033448476) (lf 8412535051706494795828) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15034212558) (lf 1130525564072607792) (lf 15034212558) (lf 15034212558)) (lf 3309861)) (node (node (lf 11476967587) (lf 1117024657037197336) (lf 11476967587) (lf 11476967587)) (node (lf 13356277897) (lf 1026920777712959542) (lf 13356277897) (lf 13356277897)) (node (lf 2040037) (lf 7674512144379207122956) (lf 2040037) (lf 2040037)) (lf 3490139))) (node (node (node (lf 1122313) (lf 85769020735499) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 131952938975276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271052884099088) (lf 1117024657037197418) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023603) (lf 8781559990880253329434) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 5436219409) (lf 5436219409)) (node (lf 4228309015) (lf 16107044970) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 1130525562327777302) (lf 48934106603545) (lf 48934106603545)) (lf 17249018097)) (node (node (lf 5972893705) (lf 918828887084204056) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 8412670159695316156468) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 125905692565637) (lf 7822194192156302082076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1080966172667363386) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 6493947545257412608012) (lf 7315742821) (lf 7315742821)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 8486466160781729382484) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 8781397857995132813332) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 14228217940) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 12214681654) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1130514566271811592) (lf 14430150867) (lf 14430150867)) (lf 8121147479)) (node (node (lf 14161207443) (lf 116555346771979) (lf 14161207443) (lf 14161207443)) (node (lf 8120623129) (lf 8486340038001930223660) (lf 8120623129) (lf 8120623129)) (node (lf 6375956507) (lf 1130514568150859812) (lf 6375956507) (lf 6375956507)) (lf 3227913)) (node (node (lf 10478164998020038557708) (lf 123157516566552) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111747289283) (lf 8855473082258443518004) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780423) (lf 7010429355525432049672) (lf 65428391780423) (lf 65428391780423)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 1105931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 8486457122796149047324) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898083468) (lf 9150666041026793046100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171696) (lf 7010510428015306260502) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 139275) (lf 16107233392) (lf 139275) (lf 139275)) (node (lf 3959857203) (lf 13691076684) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1130512367516958732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147481)) (node (node (lf 117110136348821) (lf 131948912394251) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 123156845903916) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 1843357) (lf 1080980466318344216) (lf 1843357) (lf 1843357)) (node (lf 12027736550504854511622) (lf 1008922876978036790) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941351) (lf 8781623031379431981064) (lf 135805726941351) (lf 135805726941351)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 131950724382744) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 1116978477548781596) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 1080990369439416422) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 7674755344256643710998) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1080958476085461003) (lf 1433739) (lf 1433739)) (node (lf 4094074931) (lf 15302656100) (lf 4094074931) (lf 4094074931)) (node (lf 122609976631447) (lf 1130525562193559572) (lf 122609976631447) (lf 122609976631447)) (lf 2007277)) (node (node (lf 100065692762246) (lf 12214255640) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228309039) (lf 1008908583192444980) (lf 4228309039) (lf 4228309039)) (node (lf 15101321437) (lf 1130517868430622782) (lf 15101321437) (lf 15101321437)) (lf 3260711)) (node (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 1777863) (lf 8486421110491804434490) (lf 1777863) (lf 1777863)) (node (lf 61030211084331) (lf 5682272791614206427148) (lf 61030211084331) (lf 61030211084331)) (lf 3375461))) (node (node (node (lf 1188963496369373188) (lf 1116978477548142603) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228259887) (lf 112162266251316) (lf 4228259887) (lf 4228259887)) (node (lf 16174948559) (lf 137999850315814) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 7010528451209908797478) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 123157517262902) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 6862999537914772619308) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 765696606900404250) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 3959660571) (lf 1026915279751708696) (lf 3959660571) (lf 3959660571)) (node (lf 5570617411) (lf 9150539922645040398388) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (lf 3326257)) (node (node (lf 1026915284114751620) (lf 9150359765465805717532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181262915) (lf 9150539935839179931724) (lf 7181262915) (lf 7181262915)) (node (lf 7584194637) (lf 8781343810401557757964) (lf 7584194637) (lf 7584194637)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 8412553052910864777244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301387) (lf 1035951073825439828) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 7674755343157132083220) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 1835143) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 117660227125306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1130525561388253192) (lf 14430134419) (lf 14430134419)) (lf 974903)) (node (node (lf 1220629) (lf 1035945568885194763) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8412634126500250615852) (lf 1531963) (lf 1531963)) (node (lf 1558297154291318810) (lf 1130500274633703462) (lf 1558297154291318810) (lf 1558297154291318810)) (lf 3178765)) (node (node (lf 86322065875085) (lf 954865381221548056) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 7527109351664846848054) (lf 15369674949) (lf 15369674949)) (node (lf 15504007367) (lf 7969669054559328321544) (lf 15504007367) (lf 15504007367)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1138712) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 963856089278496796) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1080987070233444438) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 6494019608349008805910) (lf 16175194321) (lf 16175194321))) (node (node (lf 253963) (lf 16644137080) (lf 253963) (lf 253963)) (node (lf 3959840803) (lf 15034122324) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 1130525561656688652) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410315284696)) (node (node (lf 954862087519248530) (lf 810733698323546136) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004372998013082) (lf 8855464070661142249516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008927826794610844) (lf 1130525563669954602) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326231)) (node (node (lf 2617548835) (lf 1080981565829988376) (lf 2617548835) (lf 2617548835)) (node (lf 14430101703) (lf 1008923976489680950) (lf 14430101703) (lf 14430101703)) (node (lf 16175128805) (lf 6051198665889813790732) (lf 16175128805) (lf 16175128805)) (lf 3473749))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1117024664016584816) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8781623039076013375510) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 954862086109429812) (lf 1695919) (lf 1695919)) (node (lf 3557072917) (lf 16644833400) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986864223)) (node (node (lf 13745439023113) (lf 14362001432) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 8855274923874838855732) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1130512371275055172) (lf 15101321425) (lf 15101321425)) (lf 3195179)) (node (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 1777861) (lf 954865382698156090) (lf 1777861) (lf 1777861)) (node (lf 58830516477995) (lf 6493929530858903093260) (lf 58830516477995) (lf 58830516477995)) (lf 3506533))) (node (node (node (lf 106507) (lf 11543863340) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 138002266234954) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007157) (lf 8781505954281794551846) (lf 2007157) (lf 2007157))) (node (node (lf 1450129) (lf 102261695397899) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 8412526040109193527340) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 1130511268944838682) (lf 16711885015) (lf 16711885015)) (lf 3195139)) (node (node (lf 85231410240267290920763402) (lf 837768490630152216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 8855401024664405458996) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 1130525566756962392) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178809)) (node (node (lf 1368103) (lf 1008905283046899740) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1035951073288568908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 8781623033578455236620) (lf 7315497005) (lf 7315497005)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 9150395794262824747036) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 8855464088253328293964) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 6272631656766815633428) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 12214951990) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 1130488177992351752) (lf 16174948497) (lf 16174948497)) (node (lf 2040053) (lf 8781650089261079969866) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1026932871938015243) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 6863008545114027376684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 1130525562596212762) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163)) (node (node (lf 102264984453258) (lf 98963160465432) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1080987067951743028) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 6051162634893771505672) (lf 15369789605) (lf 15369789605)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 7822338307344378200092) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 1026937270387376212) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 6051225692985136201750) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 131953878499386) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1130485979237498892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130775)) (node (node (lf 83417800140907063963435012) (lf 15033253899) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638576115755) (lf 7896161321232462676012) (lf 34638576115755) (lf 34638576115755)) (node (lf 761933) (lf 1130517866820010022) (lf 761933) (lf 761933)) (lf 3244303)) (node (node (lf 4228112411) (lf 1026932871938015256) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 7896125297933001785398) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 8781505937789120135176) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 116557561364504) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1080987066341130268) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1080981565830152278) (lf 6375989319) (lf 6375989319)) (node (lf 16174948529) (lf 7674701301061115166742) (lf 16174948529) (lf 16174948529))) (node (node (lf 647199) (lf 123156846141484) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1130494775867523092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1711431637323710524)) (node (node (lf 47832447000599) (lf 1026906483658555416) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 9150666019036560490540) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162959) (lf 1130514568956166192) (lf 123710025162959) (lf 123710025162959)) (lf 3473693)) (node (node (lf 3422904355) (lf 125351439925272) (lf 3422904355) (lf 3422904355)) (node (lf 14027382981) (lf 123157516992566) (lf 14027382981) (lf 14027382981)) (node (lf 2040039) (lf 7231790286609372577804) (lf 2040039) (lf 2040039)) (lf 3391835))) (node (node (node (lf 1237127) (lf 918820095219302428) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 125355869110316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1513254010252525584) (lf 1080990361923174502) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056439) (lf 8191102050933888303130) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 123157383045172) (lf 5435957261) (lf 5435957261)) (node (lf 134152566636692) (lf 15435907174) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798001593970114710) (lf 1130514567211335702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640652350)) (node (node (lf 1677893641) (lf 16107044888) (lf 1677893641) (lf 1677893641)) (node (lf 2105521) (lf 918833287144243252) (lf 2105521) (lf 2105521)) (node (lf 1859683) (lf 1130514570432561222) (lf 1859683) (lf 1859683)) (lf 3457325)) (node (node (lf 125906229436579) (lf 6715389547731715719196) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712265) (lf 8855464078357723643962) (lf 1712265) (lf 1712265)) (node (lf 13355938164155175485482) (lf 7969669056758351577100) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359083)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 8412535038512355262492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1080976068272013388) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 7674584206371291693076) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 24740152582149) (lf 13690830859) (lf 24740152582149) (lf 24740152582149)) (node (lf 12819226795) (lf 15033876534) (lf 12819226795) (lf 12819226795)) (node (lf 696403) (lf 1130500272620437512) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 14161191059) (lf 1080976068271767563) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 819749697295401004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241738779) (lf 1130500274499485732) (lf 6241738779) (lf 6241738779)) (lf 3383707)) (node (node (lf 10478164998020038606868) (lf 918834384642424856) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940561512599404548) (lf 8855464075059188760628) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074083391570215076) (lf 7453115184498247565320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211583))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 9150503880653881835548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 8855473099850629562452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 6272631657866327261206) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7527046280383705464964) (lf 1106026) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 15034056780) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 1130496974353940492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577650871)) (node (node (lf 117110136283283) (lf 125353654567012) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051482) (lf 963864885371519020) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 1130500274902138922) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 6375858207) (lf 1026937269984591896) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 918834386655871030) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526567) (lf 8781559980984648679432) (lf 131407143526567) (lf 131407143526567)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 1035913683316555804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448519) (lf 1080989269927788644) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7453367393773962166294) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 14362165334) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1130512368053829652) (lf 119311441649815) (lf 119311441649815)) (lf 2105589)) (node (node (lf 84023517546408279848181766) (lf 1116978477548142616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 8486322028001467220020) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 1130534360165761072) (lf 123160269340878) (lf 123160269340878)) (lf 3162407)) (node (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (node (lf 14564335815) (lf 1035927976967716918) (lf 14564335815) (lf 14564335815)) (node (lf 2040049) (lf 7969660049559096819724) (lf 2040049) (lf 2040049)) (lf 3539291))) (node (node (node (lf 9739988966106397196292) (lf 85771235967004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 137998105485324) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056419) (lf 8191327230915257237530) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 837769590141796359) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 16643981418) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 1130534358420930582) (lf 66526426882073) (lf 66526426882073)) (lf 17249018081)) (node (node (lf 1269787) (lf 954857684640038936) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8486457135990288580660) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1130517869235929162) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 125906229436549) (lf 8486276978811053899804) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996995) (lf 1008922878454431820) (lf 5167996995) (lf 5167996995)) (node (lf 7315742797) (lf 7305604284502109274124) (lf 7315742797) (lf 7315742797)) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 58827026571307) (lf 7822257242551085383708) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 963886875604074580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960551) (lf 8191147083631627206676) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 14362001415) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 12013756563) (lf 1080980466318344203) (lf 12013756563) (lf 12013756563)) (node (lf 8120606745) (lf 837764095804915756) (lf 8120606745) (lf 8120606745)) (node (lf 5570650139) (lf 1130525563267301412) (lf 5570650139) (lf 5570650139)) (lf 3260681)) (node (node (lf 10537361557) (lf 1035927976698888216) (lf 10537361557) (lf 10537361557)) (node (lf 125908377182403) (lf 9150620987438333214772) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 7969660047360073564168) (lf 61029808136231) (lf 61029808136231)) (lf 3547567))) (node (node (node (lf 1089541) (lf 100064886702087) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 954848890023739420) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1026943874704900182) (lf 1695823) (lf 1695823)) (node (lf 1657386792527724592) (lf 7969741119849947774998) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 253969) (lf 16107044875) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 131955086458956) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (lf 1693419988264583256)) (node (node (lf 117110136283269) (lf 131950724382826) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 1080987067414872108) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 1843345) (lf 1117009263874179096) (lf 1843345) (lf 1843345)) (node (lf 98531217821735768159698950) (lf 8412670160794827784246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 8781650052977196253192) (lf 131407143297191) (lf 131407143297191)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1117019166458445926) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 8191264178321450680342) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 819754097556504628) (lf 1695883) (lf 1695883)) (node (lf 3557187605) (lf 15436873830) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1130534358286712852) (lf 118211661586583) (lf 118211661586583)) (lf 2007261)) (node (node (lf 117657878806662) (lf 12482723864) (lf 117657878806662) (lf 117657878806662)) (node (lf 11732412989545260630046) (lf 8412553066105004310580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179345) (lf 1130522266477199422) (lf 123710025179345) (lf 123710025179345)) (lf 3309863)) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 14564253833) (lf 918836585679126586) (lf 14564253833) (lf 14564253833)) (node (lf 59930564976683) (lf 6051207673089068548108) (lf 59930564976683) (lf 59930564976683)) (lf 3391845))) (node (node (node (lf 1188963496839159814) (lf 11543085063) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 138000118751274) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 7305766428382346068006) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 100064887128118) (lf 1187977) (lf 1187977)) (node (lf 105015642841255) (lf 7527082324569524437036) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 1130496975293464602) (lf 136903762043093) (lf 136903762043093)) (lf 2105569)) (node (node (lf 2080595987) (lf 94565113888792) (lf 2080595987) (lf 2080595987)) (node (lf 13356277955) (lf 1008923976355463220) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130522267685158992) (lf 15504007331) (lf 15504007331)) (lf 3424565)) (node (node (lf 1026919682161262724) (lf 6862999529118679597084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 1008923977966075980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194605) (lf 6272631652368769122316) (lf 7584194605) (lf 7584194605)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8486340029205837201436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 123159530258516) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058063) (lf 8191291198819703324692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112710479126669) (lf 1835147) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 15033909306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 963886882651390098) (lf 1130534357481406472) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 117656804737110) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638710399019) (lf 8486421102795223040044) (lf 34638710399019) (lf 34638710399019)) (node (lf 1558296054108602394) (lf 1130507971215212582) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3195149)) (node (node (lf 10537312397) (lf 963872580610506776) (lf 10537312397) (lf 10537312397)) (node (lf 14295801989) (lf 7896044233139708969014) (lf 14295801989) (lf 14295801989)) (node (lf 15504007335) (lf 8781325793804024987656) (lf 15504007335) (lf 15504007335)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 94567328481304) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 9150548916650155622428) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 1117015867252473942) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7010528442413815775254) (lf 16175194289) (lf 16175194289))) (node (node (lf 385035) (lf 837764098019508268) (lf 385035) (lf 385035)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470535) (lf 1130534357749841932) (lf 52232641470535) (lf 52232641470535)) (lf 2056379)) (node (node (lf 954862087049461892) (lf 819740897712504856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 9150611975841031946284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 2885984291) (lf 126458870415384) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 8486466144289054965814) (lf 15503843527) (lf 15503843527)) (node (lf 16711999717) (lf 6124985642184786214924) (lf 16711999717) (lf 16711999717)) (lf 3490133))) (node (node (node (lf 188423) (lf 810733698323546119) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781650060673777647638) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414745734) (lf 954862086377865268) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 93091568025196665124454420) (lf 126459138850916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1130496975025029142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986864191)) (node (node (lf 1677910037) (lf 1835032) (lf 1677910037) (lf 1677910037)) (node (lf 105015844192430) (lf 9150422829054728552500) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305049) (lf 1130514570298343492) (lf 15101305049) (lf 15101305049)) (lf 3244331)) (node (node (lf 55528894341157) (lf 10469851164) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 8855392020763685584954) (lf 14564237449) (lf 14564237449)) (node (lf 13355938164705535475786) (lf 7010438364923710062604) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539301))) (node (node (node (lf 221195) (lf 12080701492) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 138003608412254) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 7453277332776530870314) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 102263910383674) (lf 1712273) (lf 1712273)) (node (lf 135802505322663) (lf 8486313016404165951532) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1130512368456482842) (lf 15101272277) (lf 15101272277)) (lf 3219847)) (node (node (lf 102814874558611) (lf 918833285130780696) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 9150548929844295155764) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1130534362850115672) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3359035)) (node (node (lf 10846928735012479320070) (lf 8412526031313100505116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 123158993387596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 5682272796012252938260) (lf 16175177957) (lf 16175177957)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p33858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe0cf8cc905ba057c4c3861113110fe621b86cb04ce021433986711a1e336c6788d0d00be041c7bd80af0156101c0cf811b198a3b3c0af836b07f2052468a87350bb61bfc3d483f69ef7017c01b804f008e33146448f4b82be3d2a7bcc8170e653d660378f5781963c8679087109e3300743658293010a0f9413381050ce6197c78c82fd040e0b845348f571eb2343466f80f10156067c66482dd02be254a7abc01d010a1b2c3648ae70c262bb432480f51ead3d960ef8ae09eb31afc10c8617154529a6535861714d13c6614986bf06bd0f9635f8f58820b1b2c35f81051eca021478c83e505260d841338f5983a608d21f2cf191a3234b40de8061020a08dc36586bf07ca02dc06283611a9e099c1478f6f06bd0f961f283611a9d0f9678c8d2d1eca02147ac8105046e1b2c35f86730ce2199c14c8267051e08d4012802f1e12342403f8f791eea03b40748d7b193e3acc1f2835f01be0c2c22784dd02ad3de635f828f1eca021411a80251eb210dc06f4f7584e601847934f459e8a1d3a7b8c1a502913c667b28f771a123c64174810504ba353c7b88c9f01d2017412b8d3f04e202040428f59046e0d747a88f7501be1bec21b874f1e4e3cac0d28d2d05fa33ba7bbc1991ea93dd6074876d05353c667b2810504ba353c7b88c9f01d2017412b8d3f04e208dc35f8f1906be0a4c69681c105361db43b886fb0e061d3c38a81ff05de33bc0aa810919ae3dce01d816700dd3dc67b2805100ca3d6403c4f6f85d23db614d8ed703fd3dae40b874e9ed3019403c4f65820a3d6e1b08f038d961afc134826d01120a3c7814f59820a1b2c35f80cd01a20a9c078826904da3c0e0e68234820b3d0469f8f0306c2353c11e8cbf01e23d0469f83611a9e3c0c11e8cbf010a08e468c80511ea202ac0cf8cd703323424082805102ce01e464f41059e063d0469f83611a9e08f465f80850472346402880ab033e335c0578271010204147ad8f6519de017c0d28f5902921cdc381872701963adc78e8d751ecf360c79ec4391e793d967ad8f031e8234fc1b08d4f047a32fc04282391a32014405580af04e2020436686cb1d6e35d428a8d831d6635ec2158f65096e3d9c26d8d6c9ecf10e41b98063075e1e7437d871100ee0f8464f4f65836a152a75bc4071dba108c20f8d6d1aca35ec031843b06da3d846c184570aa212dc75b4f63902e1e727b0c43b00c606a47afc0cb0e461bec3d784669ebb20643924f5b86c2353c07680e91af60f9c64f4f598d7e0ba4177835f052634b279ccf390e553d5e23d80ae9eab1afc7a9c08703053d46339866700ce01a41858f189e9f04240aa4f4d8e721fcc3aa4f4b81d23d260a4806f1e8f1ccc7a2c8170e213d0e41587fe9e831afc796c0891e593cfe20f84009e7b3acc6bd4ec381163b0a79dc73b03823ce60ff8f378e0e1d5a79ac29306153cce2ef8f31905a1fa640f87e89e0707ec43e86bf14ba273c0c18f029e5f1d5c06587070e553ca635f8f289e5b0a3c11841fb836a29920f9c1f3003a07ea061c0c501863cae0e081fe9e5304440c34f2785363c960658f238eda3c8640b87229e3f013c0554f1d888e110c78dcd6d1dba35d278cc6bf01b20d7a78bc0d106bd3c5603482931e27072c1054f1180d20a4c0e5820c8ff718d4386c70d0ff53c3e34886e71d2b3a5435b4f0b8d9a19c432f8f0a9e1b03dc03c4f0b873a12b2784c6bf1e0f021c0c34f0588b61542781c1751a113c0634583990a6e12b20ebc68b09ee1af20eac1d503ae19ea04fc09f0869063e0ba818e9dff1a443744efd8d1a0b041714efb81ba153a77bc6a91ded3b2634e86e88eef1b1c76487769df31a9c27e8ef78de23bd634386bc9007200c32d47bb90221eea779c45101fe037a778c7cd0fa61e1a777c7b70f8b20ac3e24eed8f6e1f0641587c08e171afc19d833d059e08ba2bcc8110eed0ab615682a501bd124e01780310af10dc60a384c4808b1b1c40d88210e1e1c2c3e287e10fb214642be857f0ca60dc4022859b037a124a775c28d045d1e6629b8605074610aa249c48f09260e3400a8799102e1be2774c6e50c6620a441587f49dcf073c0e6833e9dcb0cec19f8089039a0a3c1174ee389b6134c08d4ee180ca3b7e07c807887fb0dfc1fe4edd811611541bf84049db71a341704ed9827200bc0fb4ed78e9e205c3b6433f8d7e0cfa3c6c8170f193b5606981b89da71e8c2d3c7f30e7116762ce85a70cf53b4616182e09d9f035c06d80349d9b1a042c28ecb8d8e1f64764c81110413b1e0e781d10cf53b160458c9d1d87115c2024ec188be037a75fc43908d53af67598eb49d77042409d4eb98a6610d275bc3af08ce158e3ce8561902e1eba272c28b0c510ff6045845507f9137e272866b09bd156e2b185610db5154e2ad85530db53ad664a8515193915560dc86f70aaa1b6a757c08b06f23aba759c55d1d6311442a64eaf883611341fe4ead8936127433c866305c23aae0f781e700693aa633886631d4f14ec36d4ea58a4e0fc42f78ea38a321b1c3e28ea19056206a116c1d304593a7e2f783f10bc53a7640687d7903e1f5a3b3c6c70ece1ff44114e9b8ce2198c74cc6091d2f14cc36d44858a4e0fc428f447388e6121406f4e9590163a4e41588289d2304640c04e8f892e126401a4e8d8be22bb2745c1d3051a084a35bc67f0d6d) (ReplayFast.packedGroup 6 0x3fac7ef8cae9fff03bc03c4ffd8aae138a381cd371dba34d237dc06104ee032c39387030ea61c8c37d876d1f36184c1504ffb81120a3c35f8231046e3dd27fcc401083e101c01c80989fef07042cb82049feb018479582030b2e34d27f9c0cb0dfe3caa7f8c8090ea53fbe66f8cc9191a3fb60ae81489fd7091c11e8d0c8e2b202438a4fdd80c23f727f4c5db1a493f9e6928edd1a453f9602f80cb1efe05427f1c4b709861544695477f90561dfa7f0c2ef179d107e0458edd080232d420f8d689fbf08e46554fdd807601ba7edc6bf0ce6199c185835e9fb334942cb8d66885310a404d4fd790321c7a7eac2e91e553f4e6798d010b2e3b7467f4ea18cb61b1c75087fe9fa31c8c3ad80cb02f2088a7e7cfcb0dd13f3633f8eff1f971b1c75088288e1f1c3c41486e89f933a4c3ea4fc79ad23e046bc4fc58afe3d0e32d8f430fa93f0e02880aa9f83020403081c11f36087c3a88fbf90321d7237fc6ff0ea53ef60308f9a9f03116c7c04fbb8e46205c38e4fb980a602ba7dbc6bf0c222fa2528c6bf17d605d45284fb58d9a011c02481a29f6700e43be807304021c4400986fb0f3a0ec279fc44d1e7d3ec622284491acd1c1e7d88f9b0eae1df43838c950f4a3e627d8c6bf19e634942ed837317d20ec40bc87098f4e032c384872c8efb1d3c3ab86fb0e0e1c443d2877c9f5f1c0c7d6c72701953c6678c82770d7e3d2c67b8d351a723234224863117d605e47d5c0cb0e461c9c37d87030e221e843bec77d00e53ea640487a09f4325e435f835f05d20a843b686fb0e461d3c06582031f413e9e12b82309f4b1d5c3e887a49f4701840318d229f3f020413b86bf1f3e10fc3188c6717d6086414e876d0df61c8c3a780cb1f363e860bc8cf29f3f349c6b48f9b08921d5c38387a507620ed41b984b71ade115c2a84f9d837608d27cdc1c104013e661b983b09e7f021479f4f9782c205227cac37309860eda7c9c59707613e3e01782349f1b0a3c11a4f8189b61542794cd471dba35124bcc0871e510c660b08f5881cb3b746b5400986323c0c7a0829300d2041435f86730cbe00246978caf04ee01f4072835f05d20bf466f8f8d1f1e25e47c08f091eaa065c662801b005e0b8c12381f11a1925e602f8f870196323439380f70e0625e47c8c73702913e3e21f844b1a723acc69e4f8d8206041c7848cf692f3057c03c804919910f5e67f8edd1a0100261eb810504fa020418c8f031e820a4c03486cb0d921afc1af82e905fa002465389791f1a192465c863115da08645534f8d9d6632f422581ad1f0e0f9c6404f8780be03a40b080cb0e461c9c37d87030e221cdc687c06f000605224bcc05f04fa02044bc8d0f197203fc43e8a6b01be176c2268cb69a1f03b421f8f7c853f0a7c06549798d961b240d281ad195232f47aa81971d6632943248cb902be18c44bc400984fa020403486cb0d9208f4072800910fa29ac68786110a8a29b46768ef30c91343e53588770c323c9a004c23d04fa02040728069198a1b2c364887d14d6184430c8a6d001219247798ebc998b19cc32f8f091eaa065c00d802f03120b8c0f88d0f1f1a3312687c0e50082025c14d84298e3e20643b743d7820a09f404083191e060a4c03486bf0ce6197c658835f05d20bf46708f871a9a3e3c225824307ae343c67c81cb1e123d540cb801b08513e1e670805f04fa020436586c91d6619246a480e7087e3e1c67c8f83020e032c39387030e6e05440a484b702ca152c2ac8d4a9f0f3d540cb8ccb02be3e1a7c7cce104fa02046a6844b07ae33e47aa819719963e360af895087af06b402f81071f1a06b402f81510292130c25d81611a8a352c1eb8c8e9f1b1cdc38187270196145407080e71a8e35247c5c08b089a037a1fcc3f901953e2640487369f0f25947c2c61112cd3dfe39b86ff90121c9a1fcc72907cb169c0a44319852603c41fc8051010a0f9403481050d7e0d7c06f82fd1eee1bfc11b83189efb032c318829f8e560a7c7bdc7070ee50c6636586c90d7e0c647c08f831d7a3acc22b86491ef606946748ce70c62176c0bc8bec9ef7340c68086310bb62bb275ecd431a0e06b466c4d43834a06a4676431985d23af467c8ce1020e0c623bec00707610c6602f81cb00d201e4647816102921ccc37d87110efa0c6416981f70b1a350c01f80749d7b3d2c21b800901d201a403c8c871e32113475e400984ee0a6c793876d0012017c03186fb19be33943ad8edd043e176c6734f4b80fe020467b4f1981da03a464b46ff83960144339865f1e3e10a617181f087f30a4c04283e500d2041436586bf0ce6197c1338f1906be0ba417e82e101e2037c7bb8f1f0dfe0fe452c82dd0ce619c408d8ccb1982330c13b81a50851261e30b8afe885301fc21b805f020e3c9c07680e9130e0214338866f1906334c023844d089e02bc767842907090fe66788f7f07f11bfe36582670d923c7c0428f851efa1bfc3248471015e3d2c66d8cf1020e3dea7a5c23919ee337c7a58cc89f0b3dfc7c082391f0733e40d28ce09f0333dc0d28cde9eff336c0d28cf08dff1b2c1338f1f0ce6197c1708f7d0dfe33c41fcc07f07f13df667c8d0f19c2332c7a5c107130d3c7e042819f1e3d261e02f82dd02be0c640a487359ef21df237fc085047233dc66f805f020e1bfc0558037009e011c6648f4b1919)) (q (ReplayFast.packedGroup 6 0x3dd603f86bf1a6e354c6b78089051e408c11880eb1a4a08dc7ba90cd86c2351a864c51502f201fc36586bf06564324854808920460a441188235037607348688d67219a113c869c62701be190407ac0f504d9434635f90cf81120a4411a803308b21012866c05d1ace35bc692845d01d610f413f862b2197164479750c9865614540ba817900fe017422390c508c603fc2298a691a6e42e4045840101c600e406f8407013209bc81d50c5888e145403f86cd0d96430c045845908021014203803306f210d486280f1218e037c1488d38a187017435f8d371ade0224811829101d6430a534c453052229a2863c07f1ec303ac7b050c58d7e09bc13a80df046a03cc69750c3846a34940e6827f21833454835c0cb007a41aa85fcd83098633ba85eccbd1e7e35e285dccbf1e7e35ea83dcd591aaa32cc28a907aa17334f46578d390a2a3cfc69b50b79a5e190469c50518dc6414285ad0a31a6142ce3718d3ea1631cb406550958a520cac2ed85150a2e4214110822307ee31fc36f834b212942be676851519cd42b6856827b04fa35448298d5aa15b40d46988d3520a64132855c8090e01429682690a4a0c335448308d58a1531c0c853c5151a794296698827d1ab5428e8468d3ea143101c200509f82ba01c284ec15d0295426e01e8072a1330ec42c8821105d20d5a84bc01d041942560e481c70bfa3a82849c1831d6a3422848c6e31ae9423e1908ea0a11b1b8c69e504d84f64132845c4051a6d422638a87b2a10f0d2c750508584f60cac00983f50445420e3718d4c9f5701747d550818e120ed283fc4c31fc93e464048f909f633ec46b684411ae941f639180caa0f73cfc6a9407780ba01da83cd05504ea34c283bcf4b19ee41d60e08f2e87af110c22383d69e47032c79182a0a0e7168c6a250718886111c6a98edd1aa141be83782810506347a837cd2d04fe356a072c0e51ae541b6065906b8e46205c388807285eb1b8c69842f185ea0bc47505069878a0f542704f2f9e5e0802833c7d10eae0802832c1611e91418e1018ed70541200640f88010cb5418676e85151aa5417e7ed8d5880df0174037505d8e2a1dc27abcf5700ed01be01e806ea0b7164431550599a7e40cc68c505780ba01c282ac27b04e23502829c5b70c5541462ed8d729f4300e401d8cad1f42331a827c05d007e01c2826c2831a7d412e2c8820ca09316943154f4980ba343c3e8875703fe003c0028f489a1f017438c873b1a1d3c762258f1c8dff1bfc10147918fe61e42823c647055d41166a082f319c1410e35f828906bd3d7600a80cb1eba1bf23b1c7d10ec5410631f8622a0670734819503f80ce13340ab4743834e01fc3a147a78f2a1e9a129c0850d7e094c118503d8c7e189a3a1c35702fa1e4c3e88742a0773eec0655039839a07c281bc72501951cc6065846d0ac21c8a093c731024d40d60449022a0671afc0448251046540c602e80e3012e01c4817c7150e4122b603488aca05b020410e416982d2058c660502b850a08d2811c6bf20451e0640f8780a0531e841d84fc3810a03cc12e8fc2a04f0d8467c502580ca1b340d18fb51ffd408e0e9828d0469407680e811f024628da80ec9b3024a252a7cec28704153c86363880d103e2072789cf2100e12d461b983ae9163190431348ad850e3c4a3e3c3610cbe19cc8008f091eee0b8c017801b1e0607c235ec81f0f8d060e0c186bd115e25940b0815f2039060e45986bf2042060a407c811101d1af635f8aa5115e197c33986670d7a2a0417182e100aa22b46618351152a2d4418481091e1a25940ab8c8702da341456c81b509e63aea456c6bd150219cc32f82e305c2015408e86bf154a22c445788ad11660d8480d900102123c3467c896502aa055c64382e906ba0bf40b680e919e634141398f9d099a1d5c6838cc50fa2150c80fc72b0195330e67d897919c51af635f88b30d7a33640c3810b12ca3304366865f0ce2048c0b58167158633ac64283df09651af6169865f0cce1b244bc8965062e2bbc35e901f1586048c6618109027a40860da8ad8a03f140456c501d9986321c0248f0ca03733648008cc0a0331f0c3e988328f73207c3dc4f9d80c21afc79581ff1f3a33da3b7c2230ebe1d7440488190ea61dbc7cd8591202f0a843168620a02b354c2228d5aa027021c35f8233005e3c225a8c979010e197c33986670d7e0c245a882e30216061a808c03f00e5403e36483689f43021c35f8fa0a01b021c35f8039007632cc6668fa1821606740c24f5185760d441974f1f81e23c7a77fc29708a629a631e8626905320ac4148efe8e631cc440c871283f707ec0828a6b14d218442e28a6c9d6b33dc2ed8d0090ef3ad464341fb9e82199c33982970d7e0d7c0fd830b12f23d2c8048f5114ba21f443b900d0c56189c06f85910c5a03840d881b71f42273c2a6854302ea341a806c43708b2114c22f8cc51e4e03b46bc8d6f0a2a340a662c1790a8a341a0fdc6bf052e0d7c7a082fd0b4a18ac22e845f10f61afc52e86670ce2139c531854119da34f413881fb1a0e3ddc6628cbc83f705d40fd89cea017114c06f500984e209cc68d5007800a01ca802c45f0a99400e1b980149fcf111c2218fe6a003042c78447558c561714313461d8c4618ac3168437053d0f961f280610e521d54065861d04093fae40b875a9fbf) (ReplayFast.packedGroup 6 0x35e4075807f00ba408c11a8d2b0376073468b803d00e61c4440b86f9002a05dc7f9470182f611746b5837301a6035c21c80eb004201fc02e81a70e0234f413d80cb0e461c943938817103220243d7875d0f420ec42c886230c5a3ee6234840707e2102420682211ac632f411b8fb88e03017435f9023046a34ac0e6827f20d6345a289c591043718f4310417b82f6118c10d8291052a0a2c13780dd01aa14540d4807f0e023b742008f3f080a0dac39588bf08f6017431085911eea144c6914f7580ba111c7d78888917f03a40718cb091130174814472b8a2a06a403f805d21721c0c0718039088e41b2380c291052a0a2c13780dd00ba34dc6a38d2501d218f4289c1c10c4216442a18f2e82f7086c14b826f01ba035428a817b20c2354c6aa8401080e431a0bdc21b052a0a2c13780dd01aa143428985150352008403f805d02f61c0476e8401080a101c1bc872b0b22188431688891a9235a46b080e9088e00fc8364889835201fc02e80eb087a032c39188170ee71ebc234472b835201fc3958d491ad203a4864472b835201fc02e80eb087a431c83a8d228e03017463e8d6f1a8e3494075843d0382032c79787230e4a1c9c2c8881710322024310876d0eba1d4c316829d044607fc2f8823b0ada0bc210dc515035201fc02e821b08a6189c315862d0c82164407a90dd1a6e351c074827105421dc43b988090fa21d4c3958f9b0196349422390531acd086e3aa821b0e0214540d4807f0d7e10dc22e84591ace354c7ba8d6f06be42bc07582e9020e130c7f2827121991c0628a81a900fe1c04313862b1112022c20090d1080a101c69c8703004e0ab48638d2f0b4a4022444c6bf1aa635bc69b80eb087a022481182311a4a0aa47fd8d468e0301fc06b843708b2354c6b78d3701d6408c6928ffb2199086e28a80210436118c22986270c5619042c880f50e02437422986270c8203d435f80ff117e222406f48bf9a8e1b2c35f88be8e0314540d4807f0e0642e485b844701c609d47d540f58d7e022411a802501e9086e36686cb0436022c22c8401080a009c86c421b82f609ec82f85150352008403f805d215e35bc08380eb087a032c39187250e4e205c40c88090f5e1cfc3ae87a102fa422c6b7843d01d6035c06d80d308ba359c7b08701043905ee28a81a900fe05ec10d808b08b2009c202505f8a2a008436586bf00ce417c22986270c8203d48628d371a8e03fc06f88bf810a32dc134823d117d431604590d7080103d636586bf011208c411a80df039a03d282fc0670352008403f805d0d9a1b2c10d827b20be022c76e84590802101406f8627080e0de4070862d086a03cc8628d691a8a10f479150c5835201fc02e8447218e3c8c6a4505f8a2a06a403f805d1ade03ac21e80cb0e46205c3d7905f2117189c316843d01d611b282fc07f0a2a35bc07581a900ba10f4065872710121e8439288190eba1cfc39188170f5e019c06b80d308ba359c7b0821d0e0205f4081801120970ebc25b81569ec301740dd801303820ec48258d248e03062436686cb046e1c0405580b100a610aa380cd6f087a32dc04a8466843714540d4807f02f64344862870282f735bc21e90c2804305e40bd821b1ec2008406c82970e023562010cced00fe1afc0108d5906be0ba482f8361206a353469e80e902c209c46878f870fa210dc3b9862720e318b415040218d7e0cac3808d3d004a008411a4f6182ea05e403f805d21163d8423190d304de0a2c14b829120f634c48388d4101c600e411e903b012d434e7b084530c4e434c86ec08b0802101424090db804e037a869cf6108a618ac2c886270c82422c28a821b02f201fc6a98d4701d23f6c81a90531a6e359c13890c9888e3eaa7b0d08b00fe1b3436590c9011611642008405080e0de421a808d21a609bc14b907b1ec24182869d0dd2193422c28a821b02f201fc35f90af1aa635bc14b835f087a0ba47ed8361206a351c69b82711f0d422e28a86bf065643240128021004e036406d82352115086e0bd817900ba1afc033821b0e02356414b835f05d20bf469590d308a6189c315862d0c82164486f8d4ca1a70a5c35f835f05d2017436686cb1af203ac7f990db1ae53fce6bc807f0872434c7f98d3ca1a735e421c807f1ff6400e1b08d4c8e0301fc36586bf065634f40449023052208c486882351a5635cc0dd81cd04fe345c01e87011af2114c869470180ba03ac21c8f2f01961644392862b1032117437e90031ad5086e03390c90436418477f8700a1bf03a413990628e03019c864821b20c20a5c28a817900fe1b3436587011eea436e04584590802101486cc0df06f203c421a4f759ade10f486d47018436019c864851502f23dd4854843d21a235ba10dc067219214540bd817502f201fc02e844721b2437c23184531dfe41ec6a980e30072022c2008405080e0dac04c87210e3e202440c87010e4a005410d80caa1bf05e428a80672192111c86c807f0d9a1b2c86d808b08b21004202840706f210d404690df04de0a5c863907aa1bf01fc0bc8515088e436c86ec4590ea9436e02e86bf1aa635bc14b80eb06be0ba417e8d251fe709e47f94f399e72032a86cc0671eea114c5348d371a62022c20082970c4e435e24080de9eeb019c36686cb1eea022c22c840121a210146988379052e10d486ac0f101bd))) (q (q (ReplayFast.packedGroup 6 0x6a40b880f5111229443af827d00ba032c39388090f421c8c40b87af050e1cac8148eb786c235520bdc08b02f529460d4807f14a20a1c75b8a51050e3dd2528ced704f629447bac6e31ee905ee0bd86f89eeb3c7413d805d01961c9c40487a10e46205c3d7871d1dba35b46a7846b011642ec6bd8d63847a1134690d0a10a252946371872b1e3a0174065872710121e8439188170f5e3b746b6846b1af5222607a80211112294469080e901c603ac83d82891ac5348601080f502e22224528875f01160374202837906d609bc76e8f1d035201fc02e80cb0e461c9c40b88090e221e847c9828920be3dd42cb90111a413e4e010875f00ba41847c98d1e94a3022c06e840506d609bc76e8f1d035201fc02e8a5101963b5e07180eb0dc642ea528c6e30e4e20243d08f1d00ba35b42a083ae911303d4528888901d2038c075907b06c2358a444c171004229443af827d01ea3b7478e81a900fe017406587230e4e205c40487af1fea417c3a987a1011611ac7d7844d1dae1004202802706d6037c444847f0c2e184c62c505f8ebe348c37d8d449feb008478e807f035205c4528875f04fa0174065872710121d4c3d08723102e1ebc07a8edd0e563fd4814cedd08d640261b08d509feb3ebc6b44ff386c2347a7dcc2e906bd1cae045872a9f5f09f402e86bf1a4e35540e0859706be0ba41024a51804203d40b881a900fe0cac3718a509daf113486e4d5b86f203cc21a4a5194a2038c07590ba94a334b40e0827b01163c7402e80cb0e461c9439388171032202438887af0eba1e8410e8a511a9e1dbc11e8379197e108c2014a519dba35b40458f1d08d635ec395c44d0202436c202446b80ba022c2a083af02f7119c1b58407080505c6010817102f640d43808d3082f700840b8875f1e3a06a403f872b02f609bc147828520c2347c6a0859701d23eaa0bdc72b004205c43af80f50c8205ec837827705020d8468e417b81161afc11a80330806101c202844d046208dc3338edd0cde16ec78e81a900fe017436486cb01961c8c40b871d0f5e144c0bd8253015219246a18a5108d6349c2cb8d689a8718443098fb702ea293a3afc1051ab51cae0b880f51dba008478e81a900fe017469f8d1b1a620a0439586411f5e1d7a395c0211a7e346c14090a901ea022c06e8401080e431c395475f8ea60a0435f835f05d23fd20b8c0f502e20374137875f050a350c75bc0e901d6358e45f8f3f1a91350e01080f5011610141bc8f1d035201fc02e80cb0e46205c38886e30edf01748088d648ebf0084859417181ea00843208171206a42ca320c08b0d7e038407480e301d642e411a802501be11346a48253197105c6010834f20de03d478e81a900fe01740658723102e1c7437181708a2700e404d417b995a32d42cb8faa82e3022c03f86bf1a7e08c411a8237006607342018d19080e3adc01e809b197d03d628a80211e3a06a403f8d7501ea05ec69b85131aa60a4c14481710c81144e28a8021212105ee07a80210a2a144a0b8c0e9219903d601085151aea05c469b827d1e3a06a403f805d01ea032c0748d4706c205ea07ac0210a2a35d40b88d3704fa1afc39388090ea642446a9835f05d203d4692870186c200220b8c0210a2a35d478e81a900fe05c407480e31a8e094c65b46419a4a1bec6a345139aea0a3c0bdc6e31aa505c602e86bf0112408c11a8d25039a0a0486040f580ba3caa010c07f00ba00840bd80f501163b7422c840121a210146b584071a7a0dac1bc8d63007e05c46bc8f3f197a038c11f826f05160a546a68d2b047a070410e807305e31c543af423f811611642028027218a189a0b8c07f00ba03ac21d817104de0a5c6ac81a720d905c621d80eb0c4e18ac316859108d2158c37c40f582f6008403f805d1ae605c422980f504de0a2c14a8297052235346958d591a7a03a40e081a7047e35ac17883f30edd0bc602e80cb0e46205c1e387112022358a11fc4530882144c79740f582e2114c0bd8d73004201fc35f86270c82353407a8d3d047e350c03380ff1116037a11fc27101d218ac2c8805d02ee35ac8298d2b03823e6c797875307e620243af822282ef03a42208faa82e305ec6b9850f0a2e31fc010807f00ba35e4075843902e20374137828b052a0a5c1488d4d1a56356469e81c1034e3cbc06585910e4a1c9c3108819101218b43ae8753053e088c795823f04761774178417182f635cc6bc843901d6017435f81770c4e18b40b88d3d0e0203140d38d431ab20d7c1b082e905fa35346958d1785423b5c79547018c5616440bd8d73087203ac03f805d0e02356468b8f991ad6414c695827920e93e6621c805d1f311c063158591087203ac03f805d04f6032c3928727103220243ae87a10ea6421437c8d6b20a63e6c69546f980ba0ec20b8c6270c5a05ec6bc80eb004201fc02e86cb0d7e02248118231046a34ac11b8025039a037c1558d4d04da09cc14f809d02e227520bbc17b1ae635e421c80eb00ba1afc06b80d308ba35ac1b987011ab20d7c17481771a7a1be40628d4305fa34ac1b08d4d1e561d3c3be88170b221db483886228df305ec6b98373087203ac010807f00ba345c1d885910c4618b437c843901961c8c392881710321ebc3ae8fb89a2f35cc21c80eb00fe01743d088090e4e032c37cc271200505de35f835f05d2) (ReplayFast.packedGroup 6 0xde411f8d3b21a208d41198285046e1dbc78d8d451aba10fc01f841f085234823b7c4490876359485d876f007e40bc04d4d3b8116115c2a6840107da1c0c21d84791a7108fe22b8551096e022c202837906d6009c0198edd069e017435f823f2046434411a906f050a032c3918727102e202438887a10ede19046b18d228c8301741d7423f88ae022c202836b0802101c1f6805d0e0634a43ce87a1102e20243d7872708ce032c69c826f047e4132289c0210a26190421f84451a173acc6b746418a260a0c0d3802100fe017406587230e4e205c40487af0f421cdc32090351a6e342c69a8f8108b6337c2a88107096e132c0a581631a75342e1b98d0b1a5301746894d0ba06a114469c8cdb9f32184c23646418a260a0c0d380210c82025c6858021034e0a0c03f805d01961c9c404873719b6346602e8d231f02116c66e8551020e12dc265814b02c634a266dc08905060174065872710121cdc39188170eda0d3c35f8d1901b203742a884b71ac63e042658d4b19b63b5e11982370535336e39388090ea61c8c40b871100ba06ec0e681ff05e6426c66d4d4b80ba41146a58ce102c6053a6b1c0890e4e20243a98723102e1db4141805d0d7e35146908237046600bc0dd81ff05d20bcc0aa8ce49a430a0c14d4d1981121b2c35f8231046a08dc01281cd04da346422d90d49a331c8c40b876d05060a6c6a24d0b81120a0c03f81a700ba032c39388090ea61e8435f83ad02e234947ec8201040606ec00982e905e608d41db8ce701b212dc0ad417180fe0174065872710121e841b981711a16345606e8d138aa212dc1d74d0b81121c8c40b871100ba1afc11a81cd2136342a0b8c37301120174065872710121e8435f8597076e12dc2a880dd046a06ec7974097811201fc02e80cb00421afc142903304a608c411a8237004a06ec04b8cab02e2359a655c45b07df03f406f41718e4a206437e8723102e1c7403f805d1a2632d401e83ee812f01fc02e80cb0e4a206437e8723102e1c740b8803d18fe34946568373012d31fe02e8c7e82e31c9440c86fd0e46205c38e807f00ba345465583730072025e0b880968c830a0c03f81a700ba032c39388090f4234dc68d86411a6a3e0422d8d1919bd190602e83730b2e0edc7cc84b71a7211442a845138042144c6ba8f3d1a7e02248118d2d069e41bc0d3807f00ba032c3918727102e202438887a10c8235b47c0845b19de34662a8810705e612dc7f2464186e6022402e86bf075e01cc25b8039007a154465f8d1901ba3e9a289c1a700fe017422f8641206a0a5482986271a6a29a431685130f3a1e8440b88090f5e1c9c23680cb04ea42da320c45f0aa2069c0e28b510c8229a47c084cb14a2346c69d8cdf198b058c65ec2f31e9129a665e8d671a6a10e45348d68997b110421d8d3714d235ba5a8c27504fe3472320c45f034e01fc02e80cb0e4e20243d087530a262d4469a86410522416a5a8c45f0aa212dc0d3807f1f02294468d80f519bd294614885a30c55190602e86bf1a4634d40448291046a06ec100451388be154425b805d16a234dc53490c2838b117c0e1c28b207903d608382f31fc9008633786670d7e008407a8d8303863b746b581c514a219046ac851302f20d840048d2b0b76165c55145139b06144c13e844900fe01740e08c7f8b2e3cba320ca5100fe069c195864094a3038c07590bc8c83360c13e8edd1ad61124045805d01961c8c40b871d0c8235347d588fb1af23cfc2268d21197923ee36486cb0d7e118c31886490c2e2fb2320cedd1b0635ac224827d00ba032c39188170e4e20243d087530c8201a439288190eba1ebc143872b1af223ec37c8591041a06ec30b822291f709f4045836b0026100c11184070c2211a2320cd8304fa35ac224805d0cde199c35f8d2b0b7607042cb820511f60ed417482f3096e056c67641c5804203d46c181c31dba35ac224808b00fe34f48118d2b0502165c32081c51ab2069c528464181ea34f40e180e90c820a146a64a519dba3eac6b541c3804203d46c18d73038603a40718d4d197a0d846ac82531a7a176c19586bf154922266958d830cde199c35f8d6b0c5f16ec235c59717d1094e14282528387008407a8d831ae611140e18d59038a34f42ed846b0a271c04695446b804203d46c181c51a7a01fc0b786bf06c2353437d8cc51549071602e86bf0112408c1478f411a5608d41af8237050206ec17481ff0e9e205c3b6829b2005070e01080f51b06111403f805d034e0a0c065872510321cfc3ae87a9038640d469e85db06564254111800f02f9070e01080f51b06111403f81a700ba0a0c065872510321d7469581c31a7a176c19581c10445070e07a8d2b0042360c222807f034e017414180cb0a1e145c63f846b1a9a144c318862f1af2070c1e88d6a8387111403f81a70506032c39388090ea61e843378667075a0dcc2cb85bb1e5e0edc1018fb703860714351908e8a270a0c791446b81121c9440c86fd0e46205c38e80f500fe017435f828504a608c411a8cbd046e06ec01c83ef8a26025c1f7817182e6005207ac02101ea05c44448a5108d6038c075870120f511ae0b8802101ea2224528875f04fa022c78e81a900fe017406587230e4e205c404871d0f5e1e8476b80091a8241842358d551ac641ea690c23d1a413b5e0108f1d00fe)) (q (ReplayFast.packedGroup 6 0x1fc008802108be1d7c04b827d00ba05e4065872710121e8439188170f5e336a0b8c0110042117c3af809704fa115c22d843700fe05bc02e806d0cde199c2dd81710ede3f64383476f8042117c008875f0eb71afc1c7c5db154905c6008802108be1d7c04b827d08ae10dc06e807f00ba1afc0bc80cb0e4e20243d087531fe607042cb8f99040a3ee46a940978042117c008809702e240d40048d3082e3008422f84510d921b2c04b864900221d7c22b845b086e037406b816f0cde199c35f85bb071e08c411b817102f2190439fc59711f63472320c6bf1f6e2faa0b8c41f00fe01740b88f7d1a8d107e13b82811a390e3e02e806d1a5e346c2cb8f18812f004404b9035071d025e008802108be1d7c22b845b08a2037406b866f0cce16ec04b864106ea107c008836119650dd636686cb011a103421883748c831afc69b8fd904623edc1548bea86eb1afc5eb861717a9025e008843700fe05e40ba8375008a025c20fc253071f0d8469840978022008422f875f08ae10dc657809719590dd6008802108be1d7c22b84371a6e349404bc281012d011601c840d01321c7c40c87b108cd0046010801101c203a407180eb071a0dd4195838f010a011405c862f083e3acc320471d85e6176c5d1464181720d3c29f86730cce1afc6b78fc70baa349c18782f303862e8c2ed8d7a8173114422d8d68808b008400880e301d60e3c04280e9071a0dd419580e100da0eb405c854d0c5e011479f8401084615641f5462f80d20a1c06f40b98042115c05c438f9d6632e2022c1c31d6635bc6bd85db00890e367598d4886eb3acc11fccb904a634e20e3cd3f04a632fa05cc01101d6038c07480bb0172069c010805d01b60374228845f085235bc6a48cb906e6094c69c832b0bb601140e388190f3e1e3c84c41c78e7e1d743d481c6808b0eb433786670d7e18bc6934011804208fc13d832b00220fb476e845706ea1904022876f047710fc68a8f1a808b022c0108457080a0de476e8d5d18f60dac200840707da14fc03f8d230e3a18340e18d45038200fc02e80730e221c4c40b88190e9e1d6c3cd8201044608741c6838f0ada17c411d852500891c7676e83ed1e3610fc3b7464186ea00840088457047e112421d86411a2a022c22b840506f21534200847904f601746938d61007e01cc38888170e9e344a320c08b0042115c2a6840108f235ea1bac0210022115c2a68551096e022c202837906d610042038edd047e09ec0d3807f00ba032c3918727102e202438e87af0f421cdc3208d5d007e0dd468c89a31a8a119c20f823d0135268e045840506f2009c20086cb050e1cac06f80f31d710dd6008808b0042115c20283791dba1004203836b0aa212dc11f827b00fe069c02e80cb0e46205c3d7872710121e843208d5d007e1c9440c86fd0e3a070400a817308ce3fe2008c23f034e008400884370aa20dd44d18d671f02132c6738d7102c631bc6398d75087e342a639c29520a531be673827b197a34924d1c021047e00441ba832b08720fcc21b85510a7e1afc3b784cb1d66268c2ea81631aed1dbe7598d6886eb110421d8d0a802308fc13d81a7004201fc02e80cb0e4a1c9c40c88090e7e1d743d4873700220dd40e38d671f02116c6738551020e12dc265814b02c635c21bac011047e09ec03f81a700ba032c39388090e6e00840e48551096e0dd468a8d190ede03d46b38f8119cd0dd60e48551096e01746b683750996041c0a581631afd1dbe01081c90a9a154425b823f04f601fc0d3805d01961c9c40487370e4a20643ae8723102e1ebc195853f1a32070411183f101ea0dd428986210c5a3afc24185d59f8e33a2289c05d21950dd66b68f8119dd03d60d3807f01e9072622d845f1ad9004611f827b00fe069c02e80cb0e4e20243d0872510321ea43ae873f0656008429f8513038e31f40e48551096e0ebc3ae873f00fe0044009837502fa088c10e85290696175475141c9847e09ec03f81a700ba032c39288190e7e1d743d48513038e31f43b780690c1a1c9c40487a10e46205c3d7832b004214fc06e84511ade3d84111821d046e07246a388fb047618c41d8846906ea3a920e4c07f034e01740658723102e1ebc06980dd055e18b423641c7865609ec0d3807f0d7e145c28790850bb60fdc11188ff0442101c2fe800f037e07240e382370dbe05f40c4834b012a3a846378c7300a202ca3b7c513075a08fc13d807f034e0174065872510321ea43ae873f0ede349463acfd920e91dbe3068667075a19bc2dd832b04f6069c03f86bf0a2e143c84285db07ee088c5f482210bfa003c0e081c9038e16540be8c75210d144e010876f0a2635d4690c45f1a2b0a548244513847e09ec03f81a700ba032c39388090f421c9440c875d0042421468a85128edf08fc13d807f034e0174065872710121d4c3b78d251a270bac795451380d208fc13d807f034e0174065872710121e8439288190eba1c8c40b87af0656008435f90850a263e6423383af0b22101c1f8840d096e425c47f82210aa208dc069845f015e32fa3b7c23f04f601fc0d3805d01961c9c40487a10e4a20643ae8723102e1ebc1958021210a144c02e8467075e0fc425b82230aa2070422f8d2c8a270174689842988a2117c6bd423f834e008403f86bf0a260fb40458edd08ae100420284070066) (q (ReplayFast.packedGroup 6 0xec667441f8022117c69d8459086e035c35f8d451a0235cc6928979030e339c08182f320fd08fe3cd828b002208fc6ab90351a7233dc20f808717d635960088cf712f2337c35f8087030e042c664815d0076060c02e845908be11746aa8d3d1aba01c61fa84c300e2358e1d78d619ec61c423cdc4530f35352e00886bf19f634c40438d4a9aaf070c11f828b0022035c22c845f08ba355c6ae8d551a7609fc010423f81c603ac11f4021810610dc145801100ba032c39388090f4235146818c79004225e47ca8ce89abb004435f8cff1a9634d26abc0110d7e33cc6a58d1a9aab004435f8d011a6e352e7c781869a8b00440c183f10ee534ee0d581af19da25e468347738106017438480cb0b221c8c31188170c5a1dca384c05d01061c247cc4d1780ba345a4d1c05d134534a67f48d2c846708cc11b829e9a3301740658723102e1db42899016854318c41504d1380ba3c9a685d0831a9d336e6a684c319c1268e06e80d70d7e08d411881bb046e3db220fc437087610fc21c841f1e36153463989a31acd31ee63d8d7b089e35b2656cd39089e34d263dc45308ba35a263cc45f08a635e2637c5510b2a15325ebcd3d08b634d247dc1a70352356237fc6ff019522c613c8f2a8f53158c6ac479b851622c239fcd790dc635ea398c8190f511c1e044828501bd17560458400883f10f421c80e487f701740658723102e1c4403980051e5d0aae35f808904620aac06f438d81fa06e20b8cd1b04a632b204bccb304a634c2010c591208100460108011012e03a4075856306c20e3204bc09702e21cfc20f8293209200220b8c3fb02e2008429f87070e621cfc759807f1a4e35246b485d51dba06946b784450df63fec69c473f87f600840088bd68e631c1c3068171002235443cd8edd20291c1e1fd81710042025c008875f17ae107c7598d271a9209cc383441f804200442b183fb82e2008404b854d0aa2004420f87310ebe10fc39f80091a8209dc1fd473f883e0a1c1b08011012e00842a8854d02e2107c398875f087e42b41fd47318cce1afc338829518e635441af82fd0b2b13e4271441f88c605c401080970aa212dc00886c90d961afc39f875f087e1e6c1b08649083e16547c088fb0c621cc40bc8aa68e6318c421f807f00ba1cc247dc07f02de34747c18ce1020e0bbc7f2459588c61b2436586490cde199c2ca8d448f3741bc1fd475d81963dfc0a5473f82e2025c0e1873f04de18ac2d1907304e6348a39fc011012e070c0b887071aa20fec76e84391aa51c1e02e86bf052e0d7c313862b05d218b42c885a320e6418c69143fb82e2008404b8551002201fc02e8d511f02132c6718d57034a058c7ab41718042025c008817107f61c1c68a80090ac51c1e1fd8171012e0044010807f00ba1c1c3af84490eba107c3d088090e4e032c0bc8eb30cce0eb433785bb0d921b2c69386490b2e1902383c3fb012e1c1a396c0cb0e461c9c40b88090e221e841d7800700e51c1e00880210eaa0a5c2b1ceb31aa90fee0b88021012e154425b801100fe017421d83fb206a158c3af80091a62350413e863108da1ecc3da88090f2a1e8439683b5019605e447d4563852a158a1fdc43b02e2008404b8551096e004403f805d18de1d7c20f873f02f2032c38383fa8e7f199c1d6866f0b761cfc3cd4c6f887601742b1826f052e0a446988d1f03821dbc1d7836b06e62b9c6a9476f8f3a1e9440b87d10f5e1d5c23682010c5a16443104171804200440b88bd68c2b0bf41af417182e2008404b854d134600443b7801100ba025c0108551096e05c414385630ebe10ec03f86bf06e60ebc3ce87a1102e20243d7872708da119c1f88615019605e447f8beb81fa18ba2b1c43b0c4e18ac31685910ac505c6008802102e22f5e7598eb68ebb11241d68551096e01743ae836b06e62b9c7ec83b495cf022c202475d889234a20b8c011012e070c3af81710b2e3fca0b8c05d012e00842a884b700220eb40e1875f0eba0fec22486670cde16ec03f81710f3711247db8563876a158c23643fb88920eb43918727102e20243d787a108ce0ebc1da840706d60fec7ec475d80220eb404b81c30ebe1124333866f0b7600842a884b700fe01741b983af0f3a1e8440b88090f5e1c9c23680b902e305e406582811fe502e631686130c81025e00880210cde199c36486cb08a2116c22f875f012e354405c81711a8a192400485958c6216ec205cae90c2e2bb20b8c0110042116c80480978022008422f875f08b6114433786670d921b2c04b8d5502e219240048d270b76165c573861115d105c6008802108a23adc04bc0110042117c3af845708a210dc29f807f00ba1b2436586bf012e09f40b886490eba00246a98c791a82143c2ed863117da05e419280cb0e461c9c40b88090f5e1e842348f99081616547e7475d8042117c22886c90d9605c432480110ebe025c13e845708b610dc03f816f00ba19bc33386bf0b761d742ed8707019605e43c7c6410c262fb23aec05d1a8e3f647cf47078e4e20243d08723102e1ebc7cc85971a3a18c423641718022008422b876f0e0e05c4008802108be1d7c04b827d086e034c06e80db00fe017435f85db0eba2fa4309820d03763f4440b87af08d91d762c88f990b8a1e7c1578819046e1d7411047078042115c00887070edf0d846a94707886e) (ReplayFast.packedGroup 6 0x34ba0bbcf6d1a7235bc6a4808102ed128e11f805d1992337c1dfc03b213d01b635f80dd01ae00840948187005e08d4085810312f2004422f8d3b08a608fc21b805d16a201b404080cb0e46205c38883bf047e349c6748cd3083f05747ee43bf80422d44008845f1a76114c11f86bf01ba035c0948187005e08d44bc8103021601b4040841e8253004422f8d3b08a608fc22e843701a6037406b805d19f234046818cff04ea020c3b98709080e1024206859119fa32a402980af046e1872010c0110306017435f8021025233ec661875f010e061c8068031021633340ae83bf010209f42ed8d53080a10dc2268457047e35640d68f58877f04a46a582851a6104a601086cd0d960efc0949035050e1c0c39583e508c6022c20084051ab618ba094c3bf00221afc2ca812901163b742028cff0062061a094c595004241bc1df80110306017435f8cab010e25e47aa81870e060624081810b050a33c42a884b71a8a35742ed8d251ace339c66884cb05e600ec0ae8d71029a1ccc40b872f0252128c1e58d5e9abb25e469b8cdf03561ca26a2c05d19de34fc69681ab05e63cec7be4cf1850a004469d8beb0e52039637180e48e531afc04381870216040c4bc80110306017404184450bb6346c6648cdf02ba0bcc0a487390fe61ca406580e3195b3ddc6574beb802234ec35f8087030e042c081897900ba34fc6c18f7d01023c7439c87f30e522fac0654cab802233fc68483e500d602241428c7f995635122cac02120de0efc008805d0d7e31fc2a884b70b2a0fb40458405006600c41b58f091a1233cc7e98449076e1e943e887572056004402e8f9b19ed16561df8c7f0aa212dc2a683ad004241bc3338671195a25e42ca4cad875a3ec4008805d1a1233cc68083e50b2e0dcc81983b719e21e940de906698ff00841df801118fe022c20280311e1235da63fc021075a41bc1df801103063ec46bf8703050a428c04090510d7e021c0c3810312f2004469d8cef217e34b41798fe517d7038c79e47038d7e2faa1f2c01121250efe1df870301ba036c01090350e5625e435f80d7030e00bc339866707c931ee0408fe48e5700440c18d031a121cac75a470380220efc2148d3b01ba035c01081830d7e41bc3818c7b18fe25e40c3802f0206042c11a8cad0bb6357476e872b1ad135767bf823f089e359a63fcd03089e33fa214c0dd01ae00440c186bf08a210a422b8d031ade061c2ed802f046a34e2381c021077e0374381872b0e7d1c0e0088d3b004241bc06e80d703061afc3818979030e00bc081810b046a3dfc07190a31e7a176c7bb8cb68e0710dc06e80d70022060c35f8d0919e6340475a808304a608d465481bb01c631fa1dfc43701ba036c06b80210022017435f80eb1d46357469d8f83206a41347ba8979030e00bc081810b18f20efc1f68edd0e063394667808102ba032c7ce872705d23e421dfc463077e11827c1c0111d46357469d802120de3e0a6aec0dd01b6035c0088183039232ac22b8d5d0bb6359a7c1c0eb086e037406b805d0d7e3dd44bc8187005e040c08582351efe0fb476e87031a463394667808105e605741fc4f7f886e00440c1805d00da0204065872710121cdc7be85db1a4a339c7918cd09efb01746778cd71e4634b2036c43701ba035c02e806d1aaa346c66f808305e6032c7bf8fee9eeb03ac21b80dd01ae00440c1805d0d7e33fc6848edd1d6a340481982530462020c6788ca9046e032c01e840d1f76026a7b6c0eb086e037406b805d0e1235547b0cce719a23d7e040803b02ba3d62751c6730cce0084751897902f6036c35f80d71eaf061c01783e586123e720bdc6bf01ba035c0c3802f046a042c08189790022060c0bd845707ca3cfe0d58cef19ce34a62ed8cde87cb413407584370022060c02e83e51e320204065872710121cdc694805d0b2e33bc66b8f2385e63fb21f2c0eb086e037406b805d0e1235d46928d5519ce0f94668417b92f20eb435f80dd01ae061c01782350216040c01880eb08c610dc0088d3b08c2100c203817b1e453cf67bb8cbe9e47004469d904d00ba360c69e8d2b19da33541f2c08103820bcc0ae83e482f74134075805d02f63c640408f5e9e3334fc2cb8d1a82f74134075805d216602040bd4ea38022060c6848ea3206a3c62751c0111a120a0c0758437030633cc2cb8ea31e333ad475bc4571a893a8e008805d04a63ecc6544d7f802235de6848d458dc6341a0bdc0cb0e461c9c40b88090f5e1e840bd4cb98986427263cc6730cce0c24109407184fe346a010c79b047e0a2c00886bf004233ec043818700460fbc0088cc319f61afc0438187021633340ae900d0306017421b845908be11746a98d5900e235425f5c087030e008c1f740218f3608fc01081c2847f004407180eb19723ddc68140218022117c69d845d08b210dc06d80d7047e09ec040879b0516017435f80cb0e4e202439b80211a8a2fac6818c7912f2061c67481030216355e261909d19a53516008805d0d7e33fc4bc818719ca00bc081810b199e05740a482e91f392fae008805d0d7e35146808d7312f2061c67381030216130c84e8cd0804308fc040827b0022117c69d843700ba032c39288190dfa117422c80d70f360a2c5f5841f004235ba5f5c0810022060c02e86bf19fe348c6b3818703820fd4081810b002a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4202845701c905ee045805d0d7e086c0bd81870e5600c4081810b080a100c21b844d08ae101c6858233077e032c040807d19590efe02e87230e4e205c40487af0e6e08ec6748d571af108ee31884688467017469f8cef1ebe335a0bdc01100ba33e466c8f4b1a1203a422480cb0e4e20243d0817b15ce0dac1d784b709861544683421b802201744bc8cf91e963424074844901961c9c40487a102f62b9c018836b209505ee0088eb71a1105a622c8d14817b011476e801100ba02f405b80c71a76115c2a88ae70e5e12dc1b5837912f233f467f803f1ac601ca05ec02116a2011476e808b07da004435f80bd1e5233fc69180e912f2061c085876e817b00840228b5100da022c35f80bd030e00c4202817b089a115c39f40bd96a201b41f6801100ba342467c8cf31fa6112407483fb0efa0034100406d9dba004402e845921a22b9c01883791e1233f467c8cff19e63d2c67b803f01d201cc38888170e461d3c0658f9b0876164410d8d02808b00440c1806d017a40d41f289791e7e01b405e903507ca1afc0438187021600843958979209a011402e816919ce334469b803b02ba020411980cb086e08ec78e8d6f1d6635ca119c05d1e2505a603680bd206a0f9435f8087030e042c010872b12f2413402e808302d210a406541698022060c81a851300ba1c8c40b871102d2176c1df8cc882d31c8c40b871100ba0efc66b40bd808a01b401080110d9a1b2436586bf20de02f40438979030e042c11981ab1a7633846778ce519ce116c2a88eb31eee132c3248ce90862329c6758631081a05a44d54233804201b4022906f017a1afc043818702161cac4bc88bf00da41bc0108045017a08cc1eb8429888611147b343d7a026020c35f8087030e042c081872b12f20174065872710121cdc1eb80830c810f5e02e8ce119963c8c68e42338d7e021c0c3810b020625e43948d44817b004468483e519f2340467f8cf30106111405e81ab1a763e0466c40bd81d20224008818300ba1afc06587230e4e205c40487110eda1d4c05e8cd905e61bfc0ff860f037608ca05ec0e901121afc05e802f1dad02f6035805d02aa0ba480381fe808b01b40108011030602f481a83e512f21cac79f83e50d7e021c0c3810b12f241341d68fb100ba0f5c0228f611a6d01164bc83ad0cce19c4637904d00ba020c0658723102e1c44008818312f21afc043818702163d540c484510852128c02285db1e790f5e1f286bf010e061c085810312f20eb47d88011030601741eb808301961c9c40487370a2618742ed90bf213a335a30ec05d199232e469e45139a5233ba1ebc05d1a6e339c6688d7301020574261875c8253351c69785db1a9d02f61d6806d0042004483780bd12f204a469d872f02f610a2094c02100da41bc05e86bf010e061c0858103005e199c4bc872b075a19c40948c6f00da41bc01080bd010e25e439586bf030e00bc081810b02520eb47d8805d0c3a032c39388090e6e1c0c036802120de02f44bc861d0d7e021c0c381030e560eb47d883d70a26404c320c2371a2518763388667075a139c33785bb010635d46738d731fb2130c48e45139a8e41146708cdb01063f921ebc0bd010e25e439586bf030e00bc081810b02520eb47d8805d0c3a428c5f5808118e904a635f80dd046a3dfa05ec3ad0cce19bc2dd8fb100221b243658d091a0233cc2cb80bd1a763acc32483530c8102f62cb8083002233e4074805d05d61bfa036c06d1a2a04a4036802100221afc1eb808712f23d540c3872b0312042c63c82910a2602f40d58d3b0e5e33846608cdf0aa2132c01d8f7719d6329c0b4823d2061144e03685130a9a008409483d7036a3d52289c02100da04a41eb808712f21cac35f8187021631e41488b5100ba144c68d8fa119ba331c695808102ba3f9c7ac4513804201b409483d7010e25e439586bf030e008c0858c79052200c45a88a510ede32ac28987729957199c33890688a270704040805d0b22144c7cd84430eae33b466a87d105e605746874c7996a218ac2d18d230e5e1dbe672876f199d2946664876f19bd0f5e5a8801119f2340467f8cf301d20f5c2a884db0996336468281ab19890f5e0088cff14a233dc0e0808319f203a469d8d0707ae34623aac5110a163a82094c06d1a2a01b41d6812912f21cbc010872b0d7e021c0c3810b16a21d54148861d117f34943b9cce719a21dbe179815d1e911cbe00886670ce231bc69d472b9eee22fa30ec3730882020c5a886bf010e061c085810312f2017406587230e4a1c9c40b881910121c4437e87370ea6107c30e870399ba331c7f1909c8c3b1afc04381870216040c4bc805d0382005401d8cc105e63caa20fc6bf010e061c08589791992337c20f8d1a825301b40088d011a2a0dcc2208021002233e413a80e919e61d541488cf7038204a42a884b7002201741d7876f047f3acc6814129802233cc3aa829119ee0704220808304ea03a402e8d3b01963cbc3918591102e18843b6907080db0084008805d0d7e035c06d80dd086e114c22f845d047e34ec0948979030e00bc081810b046a16540368d6719ca333c041815d01961c8c393881710121c4439b8fdd0292348c0bbc2e9041501b601086bf01ba035c0948187005e08d42ca810b12f2004422f8d3b08a6036c0368c790b2205da2cad05520f2) (ReplayFast.packedGroup 6 0xc3c0088009191a34c469b8d1b19be34fc179844500da423422d8551096e03d41e98009191a1b343658d3901ce32bc03883cd085501c6023808501f202b40cf902480db34fc63b866f0cce1afc69a85bb1e322e845e783290642145c28786df0bb2174c75040458ce6199c010830f00121b34365828b0f3601140c18cfb1a02321c6798cf719b2019407c82f300e2117406f808500d901c66798cd905e6060c2ee85d718e2199c35f8671038a33fc2738d0709862e7c370831f064e1d52022c28b0042011405e806b075a1174315807107821542038c79b051619cc333830f0d9a1b2c03880f901be021421890610d7e0cac47888ff11f242bc1f882f31a4902f63398667061e071403880bd0187354c28a8d58817b19c433381c509ce1e6c35f832b215e02f46928d671ae60bcc2618b9e817b19c433384e70d9a1b2c35f90af0a2a34ac6b582f317462e7c1f884bd173a35f41ef842a80e3002443b4045808a34da036c43107e223ca022c1c5214d0086010806d212601c403386730cce011204cc5db111101c6004866f0cce1afc6458c91192a327c19585db10ee3e042dd846b192501b60e18067001219cc333806d008a321a036c45f0042019c008865f0ce6199c35f806d0a2a3564695832b060e05541758103021226343a18cd505c6047c5a4406d80ce00243398667192a0116183803b82aa006c786402180ce00447a58009191a34dc68d8061004234fc2228045007601b469b40458012323469b8d3f088a346c03080670022011401dc0cb216a3acc01d8d3880db34fc2228d1b00c21c9c40487a1216a3e042a88d35096e0dcc78c83b6808b34fc2228d1b00c21c9c40487a105ea2f5c1b98f19076100860e1845f004100ee0738caf008e3ffa010cd37214e33da008c01104f609e468f401180e234c2004c02106c2002400880e5004100260108011206a00ec0228f771e0600240fd87c71fbd00260088021008a002401d8087052601a47aa86bf06be06c406f845f05fa01b467081ad1a9900ee01080110d7e0a4c1af82fd206a01b475e8d2107c9004601086bf0076022c0088979030e00c420280dd1fb5004601d808b008a01b405b80c50042004435f8cf319f2026467b828f06be08d417480331346101204cc045002233e4679803b1dba33fc1f6806d018e02dc062802100ba02640828fd30efa3e6a04cc06d016e031401086bf052e11641af862705d218b468b403b80421afc04c8087030e00bc7c686bf0132021c0c3801b005e01140108011030605dc08281291eee3c0c0fd8fdf03e20b4c01d85db047a32da01dc6bf010e061c0818f55031240044bc806d016e332420f8cdf007605740934099808a01b405b80c50042004402e86bf19e633e404c80891e820a3c11a823706be06ec7b740998022340403680b7018a008435f83e519ee0a5c1af82e91a2e030c31687570c4e188c3e8845308ba16443d28d031f3233fa036c021013202f4036804501cb05a400440bd81ca0082036c09901161afc03681870062101406e80bc80db02640228edd0042004402e866f0cce33cc67f8cf904e601b408285bb0892165c83b88a91ff50266010809901cb03941b0872a8133008404c86bf05260d7c17e903500d205ec064821b010e3d548008189008a00247bb81b101be08cc10b82711ac9085e05f80110306332c6978cb10076057410b9030846733841388cde843700840088cf704e2409a0bdc02101321afc149806900ba05ec0438f55030e040c0d880df086e086c06580810106355210dc0210d7e0a4c1af82e900ba1c8c393881710121c4439b8f9700421afc149835f05fa004402e8f73203505ee01080990d7e0a4c1af82fd05d240d40088d0107ca3d2c66c804519f23e1c21b844118e633fa04cc0210ce6199c04c80e512f21cac185904281cb03a40108011204d026601086730cce1afc04c826f06be03944bc830a81cb00840088cf304e6409a04cc0e5004200440c180990c32041204cc09902ef00844bc82971fb5039604c8021017a0a3c0728081010634da072c011030601140108099017a0a3c14b8129020a01740658723102e1c4420f85db0df6349205ec9791fb6008204cc045002233e46808cf30132110c21c823f1a0d02660088d010106008402e86bf01963fec39383e519ee202414b87531faa0d7a022c3610043004402e86bf0042011467d8d411986021c4bc81870e5600bc0188103021602646a98edd080a100c6a880dd086e11642268457080e352c11a90a50ebe356404081ad077e032a04cc011008a330c67d86bf010e061c0858ccd02ba040c011802f00421cac0c180830132347c81a8d310b2a176c3af829501ca02f40d68d211ab102f602e80bd0195039621b844118e6354205ec05d0e4e202439b8177029102660418011008a330c67d86bf010e061c0858ccd02ba3d540c480210e5640347ee871310321c7c05e81ad1ab2158c7bb8cb3081a026205ec021008a35040088cc319f61afc0438187021633340ae872b1fba1c4440b87330e4609cc041810300ba032c0a58437088612dc2a88d58808b0084008805d008a022c76e80bd00d240d42ca816901ca02dc0638d3b08ae15442a68ae708021cbc25b836b080e25e467c8cff1a1215741d78d030f3a158411d40e59dba022c1f680110d7e05ec78d8cff030e)) (q (ReplayFast.packedGroup 6 0x208436344af900e196a256c8050cb5128e3ff865a869b1e2c1a640158dfa0052235c32b034e09ec1ab442980c222c220fc10700be3dc2202c0691f39075e35381d68807022477540b3810a02ca057c085015d0b9634682e4841701a410543ff81160ffa200c08b0805084e0348212841f01a4107420d80d20832108c069042108d60448234845f02241174231811208c2116c08904590cee35f833a87cb1a2c257415b80ce056a056c085015902ae04280aa81630214058415980ce05620abc06702ad0f7e344858e87af1a2c25a43d38d1612c21e6c68b09590f1634584b285c71a3417142e78d1a0b9a19ec6bf06790ce635f8338877f021c7484181810e06020c2c087030903161f680c486eb1a34768432980d23a2a18fc009193d0bd60048c9c85c3002464d42ab8012325a129c009192908fe0048c928477002464742338012323210ec0091915086e0048c88842f002464241c98012320a0e3c009190107160048c86838700246484177833e05da0c3c0671e9d05de0788085015a02ac0bb81b882fb1bdc74b415580ce055201dc067007505ee37b836882ef1bdc74c404b809605c60328f0c82d3011c0328ffe825301ac1e241278fa21e4a07ac0e920c90396369836881970bbc7a440c586c2004203cc0790305025e0048c8505de322a03cc07902ea350c52940798d7e1e3a036c04b1dc10046364836900da01a40088979010e19cc33386bf1ead01b600880870d7e061c017806d0d7e40aa036c6bf0022021c0c3801b004603f44bc86730cce0c3c004806d00f23242036c6bf010e061c00d80231eaa065c07e8f7702de060c4bc807900121b343658c8b192a32146418c8d05e6176c0af8c9f0f360fc4218898e809b042c01a4011a01e0134008903500da424a026c04d0022403c0048c9100e201a407b86cb206a0314065826a809b403c0088069012e40d402680e500e21b2c062826b008e3b7a062c0fd050e01a415780c5003a171410640e58656002464a80090eb6327a026c0fd002240d40348009191a0134065c04700f101360089035195e00246468d370d9a197c33986cb00e2343417080c500923ed40268cc91a6610cc0c582dd081e27e2062c0691e19025e036801080e301a40258f0c80db0a1c2d29040808b072c0fa40418782138a010c2910c55004680786bf002202241428235004a00840208cfb1a1231fc00880890d7e0a1411a80250012010464380f901be00846848cf31a0233ec12986cd0ce619bc33386cb0b7633fc2cb806d061e336417980c508621b8c2288d06808300240228c9107b2004410a8045012e40cc68880411a3e018401090150ebe354c03f906f0d7e02241428235037635441b9859700da338c08381a5002a1bf440c87250f3e032c7ca80e70f51011603f80210d7e00440448285046a0094118823704a640cc0d38071011e0f6400480451929023e080844f01bd01160048c9f088a322c030804480e3008483786bf002202241428235004a094c36686730cde199c3658fb10b7601b418780710a7e030c218808f18fa34946738d751fb235bc65b82f3179e2e845d680e7064203d42488ea4811f1b2c36682530862022414286bf046208dc11a86670cde16ec7d181bb042a023c09380e505e633a4653835106e9049e1298215018a04a40b881271a4d04a62cb8d69196a049e2068617175d03165e783f11759023e03f8cef1af6071c82c8d6d020e023a038c6bf002202241428235004a40cc1298231046e008403f81a700e203e406f83e708c101c67d88fa30012325402280710187040405ec45101bd01b635f801101120a14036823480e3002464f86e31939008635f801101120a1411a82530d9a19cc33386cb0ce21e6c218807108be11740108d0719fe33ec6808cf31a0632a4036840d061e336427382f309862e9a010c01100e2117422f8021018501c635f8089050a08d401282ab0c4d008603f80210f36004404482850d7e08c411b8253206608547d18a6900e2070c06986bf01120a1411a8099804a007403c408f86e6010420680e701360054855872080e300240228c9480db00bc01286730cce0c1c0aa40458012322c64b8c89190209fc020840d01ce40ec04d40118cde199c35f80110042424c0d381a511f6354c68f8d310ebe338c7c085db0b7635442cb817917d100860108cfb038a34ea010c1c511f500467a58021008a424c0368071002200241ec8c90802319cc333830f00221afc195808f1a4a339c6ba80610382041c1798ba30dc6185c6b9820508b615443ab84b70fa21cec0a8408f8ce6199c1878011075a0cac04c80f9011e0bac072408f86561afc47788f117460fcc28a85130bb60fd40838d2d1b0607240e08551096e03d40a887390e6e1fcc40487050ec21d0400a821d02fa00dc0478237031202ac65f407180da0114339866700420c3c33785bb00e2354c68f8d510ebe338c2cb85db1fc101c633380450cde16ec03690930ce6008418786bf065601c46928ce71aea3f641798ba080e301b402290930ce6199c010830f00e2031422880bc818b199c3388c6e817b0cac04c80bd0cce19bc2dd80c501cb0bb466e40c58d7e0bcc6728cef0a2611aa05ec6cd0d961afc5d183f1173a0f84215409980121afc6458c850e3a327a038c32b0a2a02646c1406d808a424c33986670042) (q (ReplayFast.packedGroup 6 0x2546ea82ed0bfa3392688c2ed199923d60da8d1111e9345636384a49a27129c36384ae9a230c5442544318a7610c2687c0e5012a0a64126492f868624bc2f8821902ea1dba686c513101a342e34886b699fb180467e47798bae1de2677c08501120aa467740418d560102683c53109e629a2682c17510cd340e44181df114933f6045808508fa10c267dc56b0afd237e0ba886e90d317c44854847891e129a420c86911be2104092884691bf048408f88de90d320e4430812310d133e624684ed094d33d629686a3028e13b409084c51dda129a678c4b30e1a18ca3b7c089010e0ccc67a876e99df180c1344ced8c821e123fdc7fb096533ae25985d70af933a67e586e6999b0d0c6664933926617cc2f68936926724bc2f5893299cf221c189888299cb1dbc1974ce38be223da670c02902a9337e391882e99bb035406682ae99b7123c47cc8f90961336633f882499ab0a340e9820c99a703f466881cb050e07d42de82ae99a30a1c6644ccf8be2185c289882d198133362f8821903b712d43bf832c83b307640ed867a8d9f1b3c36482cf0cf6076c19f4ccb810209c480f4cc983960832663c5590a9d331622283730b2e0eda661c27f035e3eb20c2c3370309330634c86e6997f00c464e8e8f027532e62f98c88905320a44054cb7877600d226fc06709bd32d62b58582996710342048dc6996318d43868812995f373c0b18db889bf01ac26f4cad81fe03c46e648038876200c1da4cab80aa04fa654c3f11be1329e044828f01bd1d7602f875c993f016401a4c9d8aea1ab433d4c9b81a603443134c9787be181430380b2992b09c40df8239043d324e088815899231784647c34f042a0ce2419c6df10661f2c32086110bbe19443724c8d84321844740461986b20b2419c45438a8618643724c8b85da38da644c5690afd16562cd85950fa9321e36186c10ad23f12642c3910069320e2988816828714c41e6413d8286006c09e4c818c221b9a63fc39907ad31f6320891c98f31bc436d4c778e3e1faa376c6ed0db531d633b83de98e71a9c77a4c7185860cfa637c7b90fae15f432a84a4923b17ac48e4beb85860b925f4c2c305c52f5e1d183c4979f17c42f1c4b50ba6178a5d3c6af09cd2e8e357830897430e745cfc49507a52e761ce83d696a31bdc2b24b49896619042f24a69892a0f92528c5d30ec926ae27f83cc93470e8c1ef498f8dee25e634686da923b18442f148fb8cb6145a47cc7bb094d23ce09983c491e315cc2b8803491df174c25a48bf8cba1b6a408c525102122c609a82e4911304940c948778dfa093a415c4ff0ac91d163bf8744904f12d415a877f0665209679086b690470b0c19c4821856a0cca40fc0830102206240ec13505cd206e40787ea903315ac2f248178dee1b6a408c48f0a3d202604290d48c3b166c30e84ac80a7014c05648078baa2b9c1bc8eb8900b0ec4401cd6100e50efe22d84d3077e06cc2a4472f80be130c3978ed302a11ffe346868903ed1ff601f87f381d201ca3f6d01f024e0d5a023c04701591f9e08881548fcb182421947e380b207d40f98033026a0eaa3f0c2ed0291039e08581970309026e0f981f5058a0b8a021c0e70086104c04d47db80fe018413f81a71e7116ce01e80728b5b16b42d9867a8fb303f478f819f009e098412e80ad0f2a14dc34583668fa714e436d47d18f4e0eba3e6cf4504011f263e485188f8f0b0476d47778eee0b7a3e1c7111ed61ea23dfc71b0f6b163c236436786ce1b6a3d6c01b1ed11eae145863f055d1ea617584288f43019c06f479d8a6e1b6a3cdc2e303ed1e5e14480c286c70d8c36d47958276050c0868eda8f2713d424a8f008f1f0db41d7478b80260ec2180c45f0ec10be618082f90cf51e2614b8ec08efb0bbc20f477b856a0cb23b9c53707c9098e13186da8edf1dfc25a476d9d8e07d23b5c4c302a11d8614b86288eb73b9c0f84757852e0d7a3aac4b70b2204a23a9c36d07611d3e14d87490ee10df607f81b885e30bc4039437b86fa0dec33d474d86ca1b6a024c0f700923da20bbc04f02ed0c360ab86af060d0c16182866d06191d2e7d283b08e931c54039474180c23cba37fc0610dfd1c2622087088e7f09cc68b473980c61df239bc0eb08cd1cce0318ff68e5f110c7ca472b80fa40c2394c0551db11c9e35f8ee4811f01ac04746f988761be2392c2791f8101ce02e807280eb017403a45818d0216022c1c6810b0507fe03081fe813701f404d421f8102087a1d9c06307650ec603183b087ef020c1fb43af80c60eba1dbc063076d0ed603183b4840b0184102420180c20802101c0610405054602f81508297017c0a5414d80be05320a7c05f029d052602f814885bf1a1416f44ab8d0612aa254c6830951129e34184a68447020411144a58d061292110c0810441161634085848afb1a042be457f8d0215fa391c81110051c8640887e28e3f20443ec4513903e144a38ec81720f91c163cb87888e071e5c3bd46fd8f2e1daa37dc7970e951b7e3e987cc8da71f4c3e146c78fa61efa32fc7d30f59196e3e987488c831ff43f6461d8ffa1f922ecc7fd0f55175e3fe87da894720ac25145d390561f9a2cac82b0fc1163e3ca87b4869b1f441a645638fa21d3200ac8190029158641386c68a2f20943634513903a1b1a25ac81b0d8d12ce41186c68963) (ReplayFast.packedGroup 6 0x223e484881e849b24d430188d083232204126807f0d0a17a403e8927036a223c43685610df60642447c34910d921d61a4834710b517660ef824e849b21dc36c85e900fe020c03e824d111e0d2446486071aca1fac3f7880f0cbe1b7c20c8417070e118c48788c1071221d448885d9079a122c28f45d989d21764685892a90eb1b643688565036a13a42828d0b10e9243e6b2853f00fe020c484c7ef0dbe1472464c85b036a2322460c86b036a2492447c083010224742f487678d0a23ba2ecc505124a0e242818910849b1a140418081068e2f3c041807d01021d9c12686310966176420b48778d0a17a4041808110ee181c2ff86051212243c460834711de247243bc88f0d0a17a448386090c022334498892d068e23bc6b247f190ee1fc26b6cd6d0bd201f404088c103be0d1c4848a51849e294440f4d6d8c061824487488f9ada21ec304888e9adb1a142f4807d0102077c1a38767049d35ae16483069ad31a6c3724d6789ea0f326b2c083010224726b1c28704213586017801b03ed357e0e5820e9abb17cc2be4d5781d23392064c36d007e0bbc6ab87111ec63dac1d880c90405356e33c830a9ab30db41d94ce5900a33926abc16100e924be0e0892e9aab0e2465a4d539aa635542fa85f3180935566a98c610bf2303a6a9c5eb0bde17b46034d5186920d2c5824d4f8a620f924a1c529128505ae0b58d928e5700e43954d4d89a63c12077c1191e0d011e07780469a9709442c68d49839a07d20c7c529031d351e2bb80349a8b1a4474a86e49a871bd4324440383a6100a6a0c27f05d61bfa69fc5a50421188e22b854c8337066c0c046218c42037431145958ad232e430985948cc319a4330866f0cea075469ec287041934ee6cb81611c09041e03f8107034a3d7269cc4ed09de308a69bc817037134d62fc857c99a7165c6694d338a4a123c2524ccba05a1d8c6654d318cea0f12697c1bd03fd34b603580670cea19a42734d2b83821d02129c2791f79031606282529a5336b42078d90908f14944234d278ad617b42bf4d258cea19a42714d238dea23d25ebc4950a6e2f5a690c6910dc9347e30480a9086920160098005100934760fb8d1b8c0e1b6a68cc5cd03ed345e24684a49a2308147a681509a1f20ec44c81471109341630381eb18eb31d476d4cfd910a20ec188887e99f301a403382c10615339e7b4801d0415032e0b080ca99cb1ce41004ce3846a0b2419d4ce1837a334e1408200991b119c3a4c7490f6528ce2d58cc884ab074c12a84028c2b0a4c30a49af81a603443154947834a041c0a8492f84f2081248dc1ab02a124661d4805507bd137e27c856509be11ca489c4b30c82177a485c6410f952406480890b128e048c519490b823e04944d74901930627fc0908b6c91ef01a4106802b01bd23d635f86da91af1a4c35b48d3892a233e357867a918b140c78048c38ad615f2445c105052e188a434c65f0fb9219e35784dc90c70b1c09782e490bb184465a856b0faa174c2ef48598c1e15b42ef48378c1202a413447f987260e8401a47cd911601ec67080d701aa1fe444388ab0f9a0d7c315883706a2184c1778e4c8f9b1f343788ef50a0a227a41fc369053218d241bc07b19de035c06a862511161f343fc802b0416338401686a702520d7c35c83511c6a39f473b8e790c1e12f449047f999de22e23e6c07b19de17441978ce711790fd638f87f8865f0214044860703d609aa15fc7cd00e501ee03d888a812739341758e3a80f7338444383f50dee06d403d8093057e0cbc462883f1dea20dc469483f90ba022c0148019010e140409d88c3107e1234090814719ea37fc28a8e02906f338406b80d50d4a233c315835f0c2e0d4472682ef1cf90cbe15f81b519c20354044832f10de08641af8351106d0cbe37b82bf0126338406b80d5010e05d41af8551065e216410c85411241216604480871cca0bac73448438a5a048467c48379cea0bbc71f407b80f622f21fac07b117a1bc4125891b0a820fd23b7c76f1bca10246f0476f881a103c72843f5910e12dc15f8ce101ae03541af854f06a20fce72582ef1cf50cbe71682ef1ccd0afe06a82bd8056082a125c4fd18e5064e2828ef4812713ec639407b99c221f447a832f00f6218a048c53319f901ee0ba852919c620dc1a1867f0116021403d8089010e158437d86fd0e0a210c46b819311ee08646f583331cd638ac198824b0122024c15f82bd07e60fd413a81ab1eb9064e0ba85290686077476d82e7056204743b782430325210e18b8842865f338443e88f510b2219c48082bb068619fc06a802b010e14a40ba88690ac21c1419782eb05da082c7144869811602142fe85fb10d214dc21983a3125d240643e8ce111ea219c33f86d10bd20aec1a180850032021c29481750ac21dbc382890b065e090c1a782eb05da0da47148cd31c4d219e18a883890b321f447a886710b219fc06a88b319ca244c666835f06a224642978cfd1201246606b80d5011224643138c8c999b0aec6664ce5857614b433f8ccd86a23332485c2bb1baa0bb419748df9d261b9a433c2bb19c221f447a867f01160224291889f0a66237c10c890b10ce0fc46888e4092170aec33f82190be2148c1a18ccd0ac21dbc1a786fd1a1e341246fc87d19c223d444f85330a460aec1a1867f010a021c437890b11be)))) (q (q (ReplayFast.packedGroup 6 0x236c5b98b75123a184434886410fd220c43fb8d210a861b9c31986350a8a2dfa0c6ce9b046e2e3c0c6885f140e234c24786110d221fbc32087e90dbe20c43fb88110a32150c37386330c6a06a45bfc0ed04ea3c9a0c6ce9b031a247430886910fde190436f8831102237ac3734b7b89d211e42b2418d891e24743f587ef0f761b7c4088519031a15042538b7b16fd2e3e5028b8f091e15ac2f287eb0fde1eec36f88110a3206342a084a716fa2dee27484dc904b2e6c5018b710d22123c5bd88250d6e20343dc86bd1be12dee27484eb09ba2dea4d5cdf70d0a37fc4d58d5514830d2451849ab8d0a26ac1a48a491482291c48e86910ad6123c3f582d50e4538163dd82db094d380e484891c9bff37fc60f4bb990ce2ee26ffc68518b631345228c590be60d246868dfb89e227026fbc8b7170a2dac5c08b8919e613c44c04df1902206342534d198de234626f5c34f1bcb05bc19d4ceb8ad217cc6754d199a32034c6d64de18fee18ca6eac6990c261b926d6c6bf0d0e1b6c29981b89b2f365c6184d198de21a1c35f86db084a34626cbc6131859364e52981251861346657380271a320a9c3834d918692276a435c54110d534661368ae7003e08a468c4d838c22185c62a4d7f8c22185c61749258c2224926bec49d0cf535ce1ee8564974f123c4088eef09491bb62b58d730af91b5e084830a8b4312740a98ba6866b1a1c37640a188fa201a010c2270d7e022c1548d7915ce009c1c0838306f202846bd86d7083a350c5e783350cf616840104bcf8dea2f3a6bdd0d7086902861548d790116028406f4d7988e211646a14d77862e25926bac2a704d931e63438c789ae731dc2f245e78ada185c2f34d4b839a0f7a2f1c8b7121e352c2f14d718d8e20546854d6f88f235b6282856483b7288452982b514a2076a412c8b71049359648788ef18c9355648788ef1851310e48788ef1885352e3088b8e9a7f1904613c8310dcd209e3428c27104e2f7268fc67f0d062dd263ec6131981313e1548d42935726ac48784b318fa313a684c39b07bd286e1a08349143534061898bc299ff316c67bc313178d33d61a08349144133ce2b589090bc9339e502834516b923462b084b30e0a1904468481b9036235a477c91d0bd623ba661c80d0d6d32d61898c8d862e25525e7c2a906d12db60e9828d0469294650b85f31495209e2f98826942f17ac2f68a4c935717ac2f68c4e92572d545c089fd12562e1249ac3410692285a496cb6d13f62d4c5b8892b8d0217b42b583451691243e2f6890e924b185c5ca49178682209a487c56b1691242640d8d0a920f31b42f98c6291ab0a4431348d3923a2812468c5e50cae15ac1998b56919b2d5c1a289fe91932d6c1a28a029183281c1a28b5e916f22dc5c685eb171d22de2f985ed1731228e0758c8c90bb17b442e42a181da0a82447c0611985200e07588028e5f06b439740f584e603d2384c0eb0e111cfe074873e910317b46aa418f868a063a43dc28719cd21de34588d2906717ac419487585120fba435c48d19e9216e08090468fc306ac3f0473384fa1cca42cc5311355207e02c8d4a8fe30a1c69f47698a76347a3b3c5ed19691d962f5885880130024762466180fe020c6808edd19fe020467b903519e64344684866f0cce2322126c0d900ce009c06d8ae700d23f6c008422d8682228a0c8c59f0cc10306146822c816b02d436288810bd201f404086030c0217fc126852f01821dd40c887668a3b115c2ea40c180fa0204436885b018221aa126c5ff0c0218b46b689068323180c30081910bfe220403f8081119a093406980b1015e01443b444178c06180412680d3111e02ba126c6010ba906463b28417015d02d60c888b7016a093403e80830c0617fc440851d03e637ea28ec5ff0c062332126c191049a22da127c379078909362ff88810322147412780b510ee101c03e8081049a1dd43b3c76700fa020403f8deb05ba065c6e047758baa037411780330801093644081910a3a093c43a824c8ecf07cc6fb4417803a007c11780dd07fd093644081910a3a09342f480830102171445487670ada179212dc59719c902d644081910a3a21ec07880b48183207c0ef87f0817f195428f40b5849a02d445b88770bfe101c05780510162233403f80830332398a05ac8770bd202d406080bf010601f404082370c0e180c130825b126239fc40f87ef053a197c3ba87b5082d21ee44081910a3a093443b840711a2034c1ff8033003e23043b288b7110221dc20380b30bfe07e443d48c18d0a180c04e887106922302468c877080e093c05880af003a007c02883ff01ba08bc45b887b80fe02042ff88cd0ed30664730424f849a21dc2f4808300fa181c3018931103e1fbc32f8419082e0e24231891710f624a2126c8770bd2020c03e8081126a09342ff8347125a077c12787690cbe106420b838908c6245443d8926914701fc0408820911f007c200487b8db21b44415476581a2034c117803307fd14760c888810bd201fc041807d010214fc447887b126a09342ff892d03be093c3b287c50a3921ee4408685032214fc44788c1116e17fc2f4807d0102228c43d8a51119b228c0ef887a9193165c2dd88a8918317a43038603126223bc40f488f868e09342f4807f0106230446a85ff111e2332460c5e900fe020c30386031262) (ReplayFast.packedGroup 6 0x244419b8215084617044544815870204647678ae688471a1451f425784ae108c64b441d902a107435f847b18f208541f689aa902b089c35f80b900fe01f410a83ed0042178c4d58c79084a20546f98df5124a0a9c6f686311251205640a83ed042a00844d589258de236b248fc6ab0b7524260458e8f079a0f941bc812d0069234e4928f0e91a32e645cd89071725233648487649193150428c48c18d3615047e74827862e2702410cae7089a10d2127c08b006a04e412748198a823512026c08b079a0f941bc804c902b0604069803115cd1b0629b83a511e502e605c853b01521b0440a8f07034632ac09f826d003a0a1411a4815805e00c411a80dd15cd1e1e00f81f68f0b02a429d82a91af209b4573803119563c1c0d146c181721b0420dd021042a06d455e81b507da106c48e8ada8643009c190475f8d0e1bbc36d46e1893600d2360c0b9031b089c0c644fb8b8a312a191c5ed1031063619182a9031a35e40138ae6895b1afc63c441b891e02a429d83ed0fd61fbc3dd86df102205bc0d1811d09520e1c3b4844d15ce00c400f813f03450c8e045845915ce009c1bc90d70ed10c8606d8ae6831b02a429d808b0552313c6bc841b1af502e676e821507da06345b690cf017202fc0ed893506920d0419085670ada15ac50f8a1d0b761a24333817d14350c86247834106921b0c36085e50fd61fbc36f85190a82286c50c86f71d3613ec51286910e46381415984e910ce28220edc0bf219e08541f681db19ce0c8c34484ad13f627dc46986110fde27f436f817d10220c843af44ad8d8608541f6834516a6247430887e90a8a2d543fb84e90a661bdc2b284630c650c8e05f86c30d82433c10a83ed125a2334247856b0bca1fbc32086df10221b844fb8321064612b430886910ebe24ac460853318f11b861f68215017e1b0c466856b0bca151427488151255076e867821507da172c627847d125502fe67a88c88173063476e821507da02fc34287cf0172076c32788ef13c1193e34288ef0b9a2a9c0ba88210f061e143c3880f0c821b7c408851f186a122c2488d0b0bce30642748c2f0d5613720edc685121e23bc6148a4d0c9e2f9a05cc18d017e1f3c8678b6d1dba08541f680b9146e123c0ed85cd14aa0c5c4a541db94420ad452986851496076c5288351096a284c3e285190a821b8451e8ea10d5e159c2b485bb149d02e63e78685219e2db476e821507da209c05c817510421e0c3c3880f0dbe204428f8c310916194c2488c17183e13ec5bf86b7062613a45dc44fb89f61a9e35384dc81731a245f68bdd024a2f840be86670cde16ec05c813d19ad209e468817510421e1c36f8811104e30c2468c68517da2f745f2848f024a17cc25887bb094e13a45f088158a6611e45a847cfa19e11ec627464f82ea204477888208c9b12a40c1c6c70fb902fe0c6821507da0cc42e5818316a627ec5b88b7302ea17ac05f864d0c9e1794485851e817f12d45a487c5017d060e0c683310b961a245b68edd042a0fb43418a17030628543e7839b0a6615bc1ef81cd046a0a442dd8667102d060e3418a170d122d6c5c281750a66060c40b47cf8d0623bc5ca8b5d0bce05d43f786df10210cc65b6821507da24b434188d1102a243c5ab89ff02ea20443e587cf0c821c142f3833106663d445c5834f05622d343568306902b22dc5ad8a03102a05d43e7870506620d3c5e748d18d0612d43e28815121e23445ab817513fd20565ad8a0302ea20420c6c21507da1afc0c68689102a247c0be8a4116d5247e34486bf123e26cc0be83490d82295c2e08a4293670d240be8a44923f1afc344891f02fa1b042e08a571705247e344891e902b00840c686bf042a0fb44d98685102a2dec4778ac296ff23bc6194b7b8d1205f4610481593661a140108d19031a08541f68b7b16fe23bc34486bf02fa17042478dfb102a129c0928a44902b1b1c40a88d718a52dfe34486bf07da2dfc0be86850b82295c62a4b7f8d7e05f462c4b7b8d0a1afc10a83ed16f623bc344817d18b52dee34486bf02fa317252bc6990c2e179c51f8641069e309a51fc48f0ada1a642f387eb0fde1c8c36f82b11bca204250bca0511de280a4d9c3ed042a008468c818d1a3e1a2435f89b302fa28564778b8693671a2435f891f82fa2e12483c6131e1d236e184885f822206022a2c48f0fd61fbc3dd86df1be1063668c8021044e3b7410a83ed1356178c37b8215135614cc11482270d7e3a6c36d867d0cca19740c6846f0a87150c2a28e030a662dea2a2c65d0cfa35941a486111b02150451f84f909b9150e10a85430a8a35541a48a388a8b08542a28a17149a1a442b5848f0bca1fac3f787230dbe0acc4088a1502de0d646714545869204942a2848f1049178e22c86268a8b13a427584dd1885150e52b83491ac911be2378c33062e26ca237ce9b0a861514237848f0bc6342c40687b9203a129a2f1c4e909d6137451e446f9d3614cc1a48125091e178c25884b50f761f14253881109d213ac0b7856509ba247c19d847f08de329a2f1c48f0be6178c412cd71094d178e27484eb09ba31022a2c90714aa123c1a48125096212d43dd87c5094e1464274854109ba31222a1cd9318da123c2a184a70f6e1f14408816f06260cec1ac8bd28a8713a427584dd188d06364d58e9b046e22dc41285e3031a)) (q (ReplayFast.packedGroup 6 0x27e22a2c07d0a8a11f46278459100e02a4292822c89f715b424786830d7a1fa4400881109f6179a16bc5171d421b1c16b84a680fb172c03e44a38c2e1a64372407d8d060fb403e8a7b106e31442f6856b0a4a123c3e5851910222ce40b7834710da02e425a8bcb0dba0acc25147cb8ad617b43e586df0c82145c1918347042a186458882b30d3a12ba41bc68307da1964292883690e30c4c58548378cae29923afc38918dd1966341852516660d1c2f884b50f8a20440b7886d1a01195e1a388e480fb1bd4154841b0baa149403e418d831a20da03ec22d00fa20da211c34f05620ce215bc5cb10e2108c15b8349024a14b40c486831dba0fb432b80a10baa10043e788fd01ba00cc11789110ebd195e6268683166a17ec0ef838b896215e438f82df0cae15fa15bc18907da1de40508b84802b1a0c2fd81df0962383c7068e0b1c2215e43dd843d00c60e2c16f865905720adc253801509721e7c3c74871831214b4116854489f7085450a4423884614b40c48a13045a028427d85cb069214b4341887111ca0fb443885f10a5a1a0c1a484b50ba622dc4988c5090e321c41f683490a5a1a0c2f684b50ba624d2438c5cf18a113ee0c480a10b9613ea050c08b0a66028469180dd1af219941b0870b06720604017822e89f70d2429683ed10e223ac1f684fa90e30d2429686831666243c05c82150c2e1864189892c8b931a0c59f85f119b502ae07880aa89f71a0c59985f1096a174c45b84fa8a8b175422c844d189d0286573801f014206dc05544238a5a06241f6842310e208b437a85c913d6235c1a58d510a8a22dc47448d78d060fb449245c98be223742e48b0490e314b40c4808b07da175420080dd089a11640188181189e21b43858745069e21c2211c52d03120fb437a8a13045a285c4f5856b08460d2c2a289290bbd15161a5852d0a8a13a457d8533124d108e34180b90b8a1a0c258880f11ae14cc2114a1582de0ac419f49eb8a5a0624509822d13d60d2c50a8afc93d7284c2968189045a285c34184b10f76172c4f54a178be2237450ac6891a4614cc57d4a138dea06242ea840101ba113422c841b006600c4627822f13f306041b0833c93d714b40c4848f170214cc23e86f30aca13a448084a692271c7c644487b81f221ea47ec349024a14b447e89128ef314b43bc47ef8cb60652212c4250fb9197e164861906b21aa4201830688331a0c3008603163e27ac30b852d069202e2124c3890a561fac3f7871f0cbe22041248418883b1a0c30085ff13f214b41a5841c93ff1aa418348ed8db21b4447649b38a561dda46ec5ed0be22bf2156c47d11ba0ab24d5c3131769261e356830a929718641ac8914855b348c0db82ac925702340ca42ad8cca0ab406f8d4306b624aa49ac5cf0bda171447749318b862b7a496c5c5161924ae1488338924b249405c49298b8a261a46bc8d709d2108c493c47d0ac9235e46b8a7e924b17142e78617172d245e35583c109b924562018d6a8847185c5c1426393f227fc1c4856b0bde098c69a824508451dde1c485ef0d06145c258890f0cbe1c7c20c824311011d7e3e7812506921a0c1fe83ed12261ddc04a875f0b9e318a3afc68307121d7a489c7cf0d062c8459d8b450712145c36384ab095213a4245848d0d4e2cba488c777012a145c32f831308320e2430c8bcc8eef1f3c60286190eed23f63e7812506921a0c5908b3b0712145c18986c7161e12ac25484e909d6122c4338b2e91df22dc5a048ed890635b2475c68311cb077c0ed47858bda1e123a2c033003e1d1245bc56d0c2e177a444c5f10bde2bda438c5430d0623942b58871071222dc1a58d5115e61a74444861711d3170c57f48e597222bf41a58ccf0b862e2a45bc56b115312c438f8d3491133ccc37348718d062bdc1a585c508391dde5908baf03be0acc3bb486d85920d6419d4869812a21962b086fb03291f3e3e785fb0bf22c823e7cb3b0bfa30123c2c5f10bde2c723bccb0106961a0c5808b8d16ce17f41c480950ebf145c32f84188e8b0e0c1bc86ed83e20f7a33ec67d146214bc5f7467d8a5614b4514466380a202b2330ca3b0a5e2fd2327c77905bd150e2f785ed16c511fe2f785ed181111be69a8e9d1a15109636384aa884721a420c441d96c62d9430b80b88837113422c864886630d641b4426393f227fc1c486ec84af1afc1648c9c845b01f4113c6bf0dea0aa413382691af210941318ae70cca00c40c0833e83b715ac2f6817d9d9615fa05cc56b0bda244a03ec0b9083601f205cc07d0f0a063403ec0b9044e3d4c33081db0d1205f411381db0b963b7405c807d042a0fb447282570c9e08b20edc227017201f410a83ed084610740ed83308847089c3e7422d8d0a01fc43888650bd6245a03ec07f00fa02fc475886d122a23f44448745045910763428257121e23bc498425786920d0443242278116089c12b832108461074226847f01bd108e12b86bf0d1205f220ec2571dba089c05c83ed0042178c35f817d0cc6199429986bf0ebe08a4113821502fa1bdc33e865d0aca13a420e854311da22dc67988e8883b11bc47542578846107476e8227017201fc03e80210bc6095c6f78df50b8201fc03e89251151095e1f680b911ca10744938215014e095c2b788a912221a1452b492599aa165c6f44423883a02e41f688e5124e) (q (ReplayFast.packedGroup 6 0x14e435f807d18f218142008033003e140c484407d802a15e4026807d092a17242f88edd0d0a0fb42938521080209245d480310d220acc0aa850909ce1aac5fe4521892a17c434486850d7e0fb430283a301421b041ef852105661a74189850918ae1aac76381f08a432f2c1d2c317132901f62e480150af2013404583ed0a4e01f41a783a50baa2fdc06e84910a821c2c419816f0a410e962e480150af218442f8804d07da18142bb869d0142268c1898c3f0a863ba424888330a42118c0b783a50eb514263b2856d02821fac28487228aef0fb45de8541028217045e2407d8b8217c403e857706262f12026c619009a1dd22bcc5390d7e149c600860518f2317402683131791028633a80a0809b0e8c30283210a7221b430c817f031a03741158ae7003e0e0402683e30af1147e308891d0daa177c10a834f0caa0cf40b7851e8dbb1244464459b8592166a36ac6110bbe194437346a786b2186435789148cb331b42fb8b4487070e0c60785fd168517264138c5b0cbe17222c1c37908010e0e2fa85f71641093e24a824e844f089c2fb85f31675089e63085fb1685028629b83a3078a181419086770ae60e0c2378ae7021611342bc8180802b005419082270b06028454045838b06175422c844d048a028432c85cf18b519662c180a1080200cc2ea80dd045e186467b45c9978e0c444e0447f868e27c2050c5cf0141105e0ef8a64849f13dc35340a1802a0c840508227882e10040198031003e0e0412740a18142089c5c442498a4e300a113c5830baa116422682450b06028400a82490802089c23f85d501ba0e041bc8539078a022c1f685c9069e17142bb45c9832e1c2a124c5830142196420080310baa060420e822708fe00cc06e822f0706116476e83ed0c3209242e48c508cb30d2432bc34713e9172634284b30c82195c477459b922a0ce22bbc07d18ad151635685770cf5150e2a08c3e883b14a452441f98a4e2d82050c58308020e0400f80310066175422c844d01ba1074190801507da0284122824f045e18642a18539121213a42a281f90b8a29fa2a1c5d501ba10040198459089a091411786190142150c1c180311dba022c1f681810e1609241a7807d1705160e20b8014874b14dc1d2424988de19b42dd824908060a4c19e43a5814a0e9421a45798a6e022c360803506f210d40ce83c488df0cfc19d8423851e08ba20ec41d0029093e29881b5049d107620b84010066175406e844d08b2091411786191969105e34586010a6e348a156ce9d0d6d0a962bc871f05be160c1c3811d0789098e524852f180508b645b8c5680430bac3f587210b35005600a80211585089e2ff87448043173c010407d8c2e22dc7988cc08043005403e86890bfe348c0508021084214cc3a28ae701ba2dac0c686191356308a0c6c7cb045d02862ff85d50802113422c8c4f0e8901f600a84170c0208b401080a11846180437a802101420054190808b031a1164573803300620de411390d700f9089e1ad829106720cf433284fb030101f6300822f0c32089c120807d01bd063637a832101160634226848101be0d6c1528368831b180437a8021014200546a182a5031a148c691865d129626aa0c6c18d044f0c4c131418d859218644368359045e100c017818109f6197418340218c0206340108226831b0aa4300818c845b105c3008015045a02845b5422d802a180437a808b055208b420d82ad16d5105e00a85d5080203742268459006609141178a77082e30ac5fa8527048a2cac20cc6850cad105e2268459048a186453b83130d0a2edc5d28b090a4e195a131c685176e195c58442458c06313a120c529146107e62f6881b116d050645b8f31094502d62fd8512813f34543ee407d8a76027a00ac07d048223b403e86d10c02175422686d90482180c2008033003e17fc0fc837906d600c420b80b50bd23b741f6824504c6106420e85250282407421183470029108e47e89f0883b159427484190d0604fc29281a302de2e9c40883890dbe2c841a385168833318c18b89c684c71de440342458a4a091403e85e90da21b64301860104821754226856509d21a0c1f682630ad606d432b85c508320e24461846f0faa174c4774263848a01f42f486d10db2180c2ff860104821754226856509d21a0c1318347036a240468685c884c72cfc18b8974848b14941f6807d0bd2180c30085d508020374019822f0da2113436c82410aca13a42ff86d50702108c122856b036a171420e8389136611bc6a88262848b171412244239722108c5c582570a8b2d3418a8982856f0d1c0ef8ecc8483173c120424588462bfa120c07d0c0214942ff86030bd215141f6807d0bd2180c20b85ff0c0217542008379003e00cc0fc80dd045e090429282450c320adc59c83470eee300a15bc56b0a4a1a0c348848f10e20d1c3bb8ea105662ea2124c20b0b75091632c8c50848329f42928afb16c20e243bb8249064609041228df880fb173c15b807d0dba20dc0da8a54906f35dc403c1b514051b7603e86dc8f9715cc6a546dd9502179e4138c5a8a8b2e146268b3517fe0d1c0ef83891d9913ee35f8ea68847123c341856d0c2e1a6445b84fb0fd620b439184230dcd01f62e7807c845b148c29d822c80fb01f42a285e7014306d405045e78de6175420080dd083600cc018822f036a) (ReplayFast.packedGroup 6 0x144634084910a823a945b08ba906222692237c46f165a0d1c5bb446f8cbe15ac34085410a222d841f8846f0b7d144624886c5068e2c6c58583f110221f2205cc65f0de21a1c18e860b106623d429180b889f7197c2b586810d7e14ec3cc84f709f61fac57d44fb8cbe13dc27d8bbd16ee0c444dc44fb8cbe14ec35f879909ee15ac2a58681009a1a6c24885410572077c23784fb0dca20bc4088a8e89f718445e4881513850ae627b8a7a817315ac2f68681096a3a4c15c8bbd16ee30f434e82b30c2213ec750851101710ae625a87c51d261a6c248854111823a8440d86e50a360ae4159861b0e8520ce2b5868114f60d1c3f5cb2d16161fac59b4765805e1d923f5c69b092215043f548218a4e2aba40dcb4b09f62e1a0ebc6f103ad20560a381f31c65204615986a30e451fae15987ea900f1c1c1b4446f9926056401782d108dd1fae66f84fa8f9f077476d4227844e17ac2f885ed16791f2e69f87848f33180419a47858ad617823bacecb118518de1fa86368eb7242c2ef41838952060c461470b83ba0dd2376c7850f9d076e34081da8d9f060c2c245bf96962ddc4c081470a82395a285c6051a1101f624d8eaa809b172c2e086cf0d6601f456c804d0e162af4292848f058616fc3f5882f0a162b5a2dfc5bf0dbf13c44af46cf8b9a2b7227bc2c31db613dc17146c1893619ea2dfc7bb0b7e129a358c7c50a3516fe08e82e28aef0e1c699450d873610aa27dc6110d3a1b9224fc513105a1b92116c45707fd01f653d807d093e08b41a38b38845b01340fc868509f6145c25a85d31d261b7c62d8c0307e2143411685bd18b9127e03e849f0d820e9402681f90d0a063425a85d30a2e1b7c2bb848f059221b40b78485163616fc2e08bfc8b7f333c30b856d192115de67b804d03f21a140c68b35068e145c36f848f059221b41ac861902de100c28d83070a821abc61d449f809a2af20fcc52503f10e9e444879916010c862478484849f135433d41f98a4e2fba0c6c18d0bde17c458d418d97fe17f459a40a59dba137203ec07d03f214ec302839b07be1d6c0528055034501f603e853b0c0a007c05283a70da901f60c6807d049e0e6c30283df207207c4167833880fb05fc04385730ae23b3c03e8774849f0d9412741f98cee15cc237418d873606320ccc7450671063629d8605009a170419086d503f20214052818d0c321ac42df81f107be19dc0cc846e864300cc00f85710dd909261ac822b82ae0c120c6c18d01b208ac3ba41f98cea19e424f83df02fe1c9a026c39d0099067647388e30ee902862b6860f0bc101362e685390a1e013203ec54d1a59013603e85cb009a028409a8b7716c22e140fc8b8707e215da050c04d0a720f1433c819d02de0b8c050419d88de068c00e8248814301f42e58539078a122c0268b7716c22e145c380a107e2150441940a196c212145c2404d8b96093c29c83210f960f342e08135026618141f1842b086a0134050819d0d62268c36781f08f97181429c86750cf2125c4d18727033a1b52190c60500fa14e41eb83c50dba13a433a8679092e12642e089a30e4e1b541f180a508560c8440a8eab039a0ce41a788d111a62e223ccc5fd16cd0cf619d833d01121d123bcc08701120cf23bac745006a1d960bf846e8e8b0b3c16880348dbb021c04281a28dab208421946bb850a08ba32cc311179517263088d20874b0c4c1d2407d873a01f22dfc6890d7e0b3c2b9867a80fb01f42a58579892a14e46b3450f892a359a1c1c3830bde17c42f58b228a1715b430b8c911981142632c85f10bd62d1a27dc4fb0bde17c459244fb968a17f460844f7832e1c9a124c1b1015d05061ac8d6a80fb0e742e4850909f601f429c814104921b141a38b3716722c6c27b83f10af1092638586850a72142c3088249096612d43208e930f8a143460184f717ee15046b4450d8c220fc474f86d50bbe08541a78655067a05bc24242498c221a1429c8527049213dc5fb85410d361244372882f0cbe2ea415987230ada16fc5fe450b980231741f8852709ee12d461e87c50db90506342824f02820d1c3788b3882831e6430285390866143c231824f0e160504308850b033a2f5c35d850d0d3630fa285c50b19e1143e2e086208a1b2f5c2a18ee88a17142c743850d1cd9142e285850f1ce5050629c8c5d09ee16fc61e86211b0631542a08141094620b4289850f1ce6067435dc6bb07ad142627d870b073a1422385c5eb0be22cda284c5090d830d1c18b89728a131a4427d807d0d0a1b0418983170e1612cc25a86411d261f144e186111a421b9c2a0834f0e8a2ea41f885088e8b186410a84031d3e35ac3578bf68e17149c4d246c18a7218142198313151e066443645c989f631644138c5b073a2cd42fb83470d0a14e427b8c3b0a821bc41278bff0a4e12d47498dd50b7e314a27bc49509ee0f3228fc6130c6513ee29c86890bfe348a03ec62305a601f2127c6890c0a13ea03ecedd0a72172400a83ed009a01f45858b370a3e0c4c59c824f0af32cb42bbc4910a8220cc28c451f8d7e149c58d8605062631e459c407d802a17240268edd0d0a0fb41a385f100fa12cc25a86411d261f1428f824f0b7e22dc2848d8318721a742a086e48a3f1a1425a87c51d2612cc32083ed0a3e1422290c3111389147e1898adc8a13147c5e4407d8642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139a20bc41715a92e0e0da893892270b6c16e891309612e067a1857c8eeb17b43ba4b7f8a8e137a5bdc4f1137d28ee51d8123140d270e27889c2965703b45954333856a08641994b718d3a0d441a28ce896d732047e48d2696cf0a644fc47d38d161f4a5b2c38115cd2d8e345830b119221dc0ab4b618cf616ec0ea829305ee082a059c04f01652d761628eda96b714dc1d183cc916f22dc01a493188be24c231bc6370b090a6e14d806e96af341c29884f300ae0f325a9c35105760cb25a6c45f16612d2e0c38ebb03d21f1a5a4c53907892d1630986991dd12d0e1758b42926b02241488934968709fc10147f58cd61fd25a0c44904b52cee1488234966f14dc1eb4b358d0614b42894b339b8e36fc6e48449037a0db43a542bd857a037a598c2970c4d2cbe2d2820c8537417414d4b2d89fe353a595c2771e4a0a82594c2eb1bb12c9e0e9828d04152c860888156963f11541bf8128962707cc0228b11858201541714b0f832233441ef422d86f208b2586c60304cd201e084815886b70d6c403882296171aac1e085ba95ef0c5c57b4b098a62120c379882a904b12342758824960b1a0466c865102f92c0609a8efc95fb25cc2788b288bcf186c2f341fb8d1a07ea168c61105a2349a553c61319122a9c3eb883f869e1fdc41f4af3938e3202561c35d06d1271e1a789c68b2b16541758aa694ab14dc21a4355835e0d5452a4aa798fa3f2465c4a57868a144a52ac0ed087a3c9a4fcc56b0bae19044fc857e814b3b0c0524a5380b2243a528c2731aad29365268aed149f17d455a4a4d8bd617bc55b4a4b80ba41b2520c2ef085128fe21d80fb897a1e3a05ec0fb00ca02f251ec089051a037a514c44106e60eba3b5c1ad0ed5287638b9056943311240de874a942f0c5c41d4a1585da0bac71c4a138d5e33e2501c53f105127e63c281dd042a099a4f5c6ad19f1271e14c83689373181c69883de93670a440ec8ce293573bf40fb49a38a6635ba2cac6990b290a8613b82a081eb0bbc07a46e581521b92242c5ed09091e162f687848483149412048c38bda230a4c1c10902ad10be0198cbe87f3017c1fc442d885e1b64216474b8b2e1d2c66940b58d0202d24c0c2a70546037a4bdc527096125c634a84ef0d6d25be16382e2926b03fc805493185160fba414c8291a1524b6136826b054608d2494c95b062e29da04ec09d1ae9249e230891f0a9510ce042808b086524960a9830a916f0b2c45b491d8cd619b408d45b58b6a19ea419c3a9106505fe01a817f06791b0635786c0918307bc46041fb858232720e3c23b03f6071a48ac6ab1af9243e045890e83f73d040fd823d0465244669d816702be3672487c3790069242e200857106f20f7a484c34706822c4a480c2a904d91dee1a0877a91fb0a3c11a48ef8d223362476c5db043d23ae33c82e291d3055c18548e58cea0f7a03ec689119e1a2445b807c91c71a1468f48df8526083246ec2970c55235e160830c919f0b0446748d186863d42186c30d0609230675588711181232e35682cb0cf5232618588c7822a19ea460c12b05c522de3578d7c911304ac01a4871858a0b1c01a4833872e20ca165c2cb10e113462688881899219ea438c2cd006920de14a820c906704d443182e5058a00d2413c0a90861206e43386af0feb19e418347e58a82304a3b3c54113711d963548764821b0434087867a84931a441244765859a0c1a372c53b0fc91ac62fa8cd886b70d6c06f46a78a6a205a32cc09d054e09a2327c4ef1369186e30d84eb09e225c230dcb2709de25ba2f3cb2b166213b44bd45e5862225a22bac15509c5148602483ea89f708541f685e4894719b477a44858ad6177a1b8ca95062a259216ac54105a90b5e3088cb11a150b56248837085a31f5c6f042b98d6212d2152c69b0fea1b92124c69b0d3a2f02113c1b500290676069855083271bbc0c94015802a0a920a0c53907c901364858484802b005402682c30592050467f8b848283013416882cf056219e416a8539028213a41f283cd023a04cc1c3819d044e231c4658c84833b0b5402686790a72050427483e502660f3416182cf072206720a0c2490282013416488710bda077c34884fa8283005402682c317120b240a04249809a0b0c53d422783be0d1c3278766809b0ae402680150bcd013611386a7009a0e9415c4227809a0ae41d2861908061d94124404d802a0ae402689c50d4e1962026c2b9002a01340a0c5211795013600a82d705722ce40ef804d0d1614e41138619080605042a186ad18ae32247e484a28a371aac33d84198aea351a16bc2b90c36209c16ac2d50c360ae440a851b0a4a106416b42d58c360b5415c42d78d4e21c216ac6910ad617b43408abd05aa149424782d685ab1b1416a82db091e344a40ac4f7157915162a280349023257c18a8a8e8feb406426247c9823a1f223f5c31512a51f261c383d6844f17a469182268f8b17b427d479989ea29a23bbca8b062a256a3a1c2b30d3a1c8a30dc01515b910961c48425110116fe24d8c9c8a371a9c4d5451184e2332a27dc6b71d3a33ea27bc4f109d626e2237c1b101bd005600a82a5809a2b5205cc8df0fe9005656c8ef90ad617b4340804d0312197c2a584fb09ee02e400a846f0a222cb45de8b7717ee077c34e82b30a4e0fc42588ea10eee122c60985390549) (ReplayFast.packedGroup 6 0x36fc1398dc3192709fc5fa4c3b88b22b9a5f2c16d1b9d28d621e80eb0b1e2f9423347379b0a10f407583cb1b8e413c38d858f17ca1cda2d4c06b01d606b40d481af1b7236ec6e28087022205b4827871b0b1e16a422a88751b86055c1e08455007e10f451a862d0c621d846e94c1180ba10f4075871d0f5e1cdc5f285a887ef374c0e98dc10796371c76e843f08c6372c20785a90bb60dbc1fb48a3806604a458f8dcb086e0f641e58d851b8e32cc01f88a291db0a0426185971875023e21f8449088a37346e48dcb0116023a447c27b1b811f6e03081c1010203ac17587db085236ec7f8888f182237440d58db90222300c03b47c39b821f0c6e2485b850a216a2d9c5910b2e33546df45a981d6118c6e5840f0872119a1a9c28b2015088611081af17e90886075844900c609f4040871d0e2208841a985971b7e33442d94353810209f422480eb1f55088607585911f5503be14382af046e18340c883ad194a328c22b821f1b963e643cf8fbf11da16a46498dc104fa176c3848221063a0d4c0bc8dc51b7603bc5b04c9388ae372c7cc87a70e3603ac12885b38b6636f2476ccd5041a0bc66e081bb04fa23b210fc0eb0b2200ec6c28c931b7e0a1c6688cd511ee08341578dbd1b82117c22b81bb046e00f46e98dcb04fa176c178821e992716442cb8dd308be1392648cf37125d32161e58dc681d703ac5fe4c7f87a2372242dc25110b507660ec823486af03a45fe429b81d209d414d8357046e08e46e0831d018131c62d5820c98df169c38b807698c728cc6de4c61807605846c24c59887a292a60bc1611b712ff601d8d8490f7094415743c7878e371a40dc45d02511fc613887ad81fa370a3c7c0fd0f4118a614a86288e7b0dcc1d840f785da36e205ec6e31ba502663718dc4807703dc1ec8dc90f5a02f46e98dc50132370c1f0828b0f560fa46e38dcf0fe236fc175881b007636e425e81ab18b21cf43d38d590f1e10dc60b481b80ca0c140b88019003624c440d81568fe318fc2d287f1142a3bdc30385d08133026421d877081330f846e380991b7e2cbc5fe878f10f61e946dc8f3718c502f63d68dd3052e02f45fe8c611b7e0f846e3878f0f4a3cdc1b08dc304e621ec6dc8c6380760ba40258d2f1b7931861ec80991b9131761b08dc2879f0f3c6e64c59897a05940a74c4f852a374c06e86e3189b15446e8400f8356017c1798c4b1f5a3f947f8800f0409312e005800d1a21312614982a11b7d310e25b8591078237240319080988309bc14382891b7e37140e082f3187708147a68946987336e461ac2fd1b89231e08988c6837f06fc13c8200986705546dc4c2984e208e414d4a3f896e130c51f47e7835a06a46dc87e71b75309e6dc8161029d307e26d8dd09837032c6df4c178b2218fc31440f980ca03e406f4c11810209ec7d6437b86f6327a602c069194a328c03790571b7a00dc0e5803f006a0dec6e34c0382da40fc6e74b2f84de09c413982771b8236fc6e981d3165d03b66e180ed04ee18c466a829d0472370251fc1591b7102f622380bd1ba121ee04c8dbf07d20f846e78dc704e6059417783e71b9a28fc3d187a50b4e3cdc0a6800f03fd02663d68dd301ee0a542d2809904191eb630687ad1b7221ec6018dc2966706ac5fa487b87c2371c2248bfd07d2373c3c787a30b4e01b46de8b3310f60ba41b08dc502ca06ac0a74b33875a2cca601c3e11b8e2ff422483e70f1e300c6e647ad8ee2374c1f08dc706da1eb45fe8449194a328c1d787a51e6e30146e1806d007636f417486af06c237141418d2f1b7e0bec0c8867b09aa303e3718dd0980b374c2248bfd07c2371c1b683af18073ea43d9863101da11b25fec4b717fa1eb46dc4bfd897a2ff23d6c0f70f5a055a5fec3e91b9d2fde075807297eb0d846e24b6588ae2d925f7c0811a551dc61f38dcc85432fbc3b882a097df165c2248fa91fe20ec43a0c01319a5108e0768281168102f6220843b1b96373404580bc853f09cc0308741053e06ec0e082370846370215fcdcd0b2209cc15f83fb087610fc6e485a31ba50afe000800d057d2fb607a8db897cf372c5f2c40707f92f8603b8d848c4736e46578cbc83672f846e281a7035636ec6dc885f0366188a5f0cca519461d325eec59706da11241db4bd79db63bf459cc055027525d64ba89a78bfa269a26cc5f912d9134e2788c1a8487134c26c81d4847b08f412182391bb908f66eb823d1c612bf657e8b3897a70b2c5d14bcd8d5e13825e4c53b08552f1e6598e1a881f2f1c70e840f1b992f1e20984091b951d26075874917891ec602c83aa8e6310245e285db07ef1ec439883f6978b102475f4bbd973609aa5dcc95312b6049449c4a3581d611b48449056942b3354668826a87e728541f94949929228d40918a008dbb04d429c86dc976f123427584a6975f18145d74bb5891e04842534baf8a6e0e8c2194ba9873a143a5d3c53109fe2e72481c52712052e6e00c802b03ed1d6e1f885ef0eb614625ccc08501121b441354b97848608f47044b958c123a9a5c9c085011209a40428019011200ac30381f704c901ee5c8807a971f2e3c5c98d870472362a5c9c23d0486368a5c8c089010e31c25c7cd891b42091c6d24b8d8a0631fa19ac60306690ab615688c2971709ac079c0f301592e2682e82a0970f1cac65d4b8587aa)) (q (ReplayFast.packedGroup 6 0x52a089c0eb00c236e40d6843d17fa00c40888129096e01846dc827b0206044c0a581150eb9044e0308c168223023c17480611b7200bc06e821301770bbc6df408f80c236e413d8103011e10dc22d8455089e37446e58dcd035a020c0758fe509760f546e7408f80c2044c2d387170076361405d8dbf011e370c0748caf07921ff46e340e986ae01da047c02f01d20a1c0478110817700ec6c281130b4e1c5c39d8f3704f604640d38dc3017603a20d3c27b022f045c03941198fe6045e00281fe822701846dc81a71b8a0a7c05b80c7035a06946e88dbb0076045c08c8d85022636fc181820305050c0e0308db9020612dc2658caf0299080e0748dc304f600c46528ca3025216442d682031ba61d6431887b482270a4c089429f80c236e40818c610291069e0308db9020606ac0a4803b1b0a0f5465740e980c236e402f827b020600c40d3828705120a146df8dc51b8206ac04080e91f5a03ac141c3d11b99096e7a6892e834f008c01483ee822b169c0008a1c822700a401180df00c236e40178ca5194606b40d28dd11b760efc08b85b9041904466e985b7041903de03080f681d33e247f881510eaa24ba030c031022236ec12d8dd3022601846e486151ba230ec3f8406181d2096c6e982951b7e0a5c6e282911b821ea4074825b1ba60a546df8061022236ec1458dc306ae069c06e807f04f600c47f889b31f59044e074825b1ba60a546df82911b820a2c6e18357052e371406e81111b7604540898ca5194616442d68c971b91096e074825b1b860a2414282871b8a37046df82830ea20a7c2c882eb125d0a7e141875101d2096c6e182871b7e0a246e282851b820a7c6e482eb0e650a7e074825b1b8604441448dc50226037401881291dc6303a141c1111b7603a412d8dc3051237141428dc106560a1c6df81c101ba09ec0188fbf0446176c447425b81d2037408a8113006200bc6528ca304b636fc1418dc90b7204a40a9820e850704446dd80e904b636fc1498dc5034e01fc01d8d8500ba112459586e31b9a3acc6e8425b86ae096c6e8844b0506361414f83d91b910a7e15087708507069c03081111b7601fc13d8fad1f52407c79b82831b92165c66986ff00260ba41db84b702b50a0e0d381111b7601fc13d8a4b007e321212dc38f00c20d5c0d380e9022236ec03f8115022609ec018901f1e6e096c6e28bfd034e04446dd807f04f603a406e8031050637242cb8d408507136c094859107f5096e06e828f1b820704669825b1b91069e07480dd01a204446dd8115022609ec0188023005202dc0d481a71ba237143c4803b0526374c6c28dbf04b62d046e4425b994a328c14140e9822236ec08a81130062329465180e90a2a372412d81a91ba20a0e26d859d0251096e014802301d2037c656873d1ba61e3c6e18631087e03841818dc5050636fc0888dbb00fe0a7c28a8dc904b6372c0888dbb00fe044c13d8591163e3b8c1e583d107b237446e38dcd1822361228ac73d1ba600a401180e901be0a0c6df827b01c200ec5a08d8484b704446dd811304b637243a08ee30a2a37423a0c0e9022231346dd425b8e7a374c1418dbf0b2e096a39ec0e90606371408a81130062329465188dd0b2216b46e4888f04b700a401180e901be03841418dbf04f6110401d8ce51b0903a612d83031b8a00ec6c280e918b9096e21b82831b7e04446dd827b0e7a06a46e8845f08b600ec6e98dc904b6361239ec437050636fc03081111b7601fc13d901f1f5a3cdc7d4881b1ba61cf422a8dc90b2e1d0421b83b08e7b04446dd807f04f610dc1418dbf00c2206c6e98fad1f52372c28a8dd108b637242cb873c8b5f2f9403b4303822236ec2d783031037117c22c87f11ba10c0e2d785b1022236ec1a782831b7e0454089802f194a328c40d85910b5a37241818c97834e09ec0188bef13671104447cae71b95206e31585ae8fe314546e5478b9876372a30ac4db103516c6011802901c203ac06f84531b9916be01180291ba616bc07080eb01be37342288c0e86070c0c6e042058f1608122d7cdd3022236ec0d3834f050636fc030811304f600c401783031b82070419585af0446176c6e58ec3181d16be03f827b1f7e40dc1c7c449088a372476e8dca86070cec11a4283822236ec03f8115022609ec6528ca305060ba417e8dc5034e0c0c6e480630e8a16bc6e9861516da11246e0832b071e049e80f812708d50e3e5b68dc1004600a407080eb01be3734226838f1b950c0e14182fd1b8a044c08a8ca519460c0c33d8153006216c440d81291ba6116c60745b98b6216e433d4745805e08322daccad01bd0a0e017820a84f7325c137802f0416325c13d8dd304fa37045b6828306b2371213dcc9704de040c01785b508ba117c22c8dc91ba2372c13d821305d21d146dc84c30ed63b4c5144745805e325c137827b042632946518111022a0c0c17e8dc51366223a30ac2cd02220bf419d427b8b6a11646e5845f1ba2325c018801b004600a46528ca304f61d1428a85af023236ea13dc5b50b2211646e5845f1ba211746e48c9704de040c01782351b8209ec6e2835f0c2a0ba43978db88b6b09bc0118029005e037c2da82350fe237022dac02904de008c64b8031003600bc6528ca30e8a327410685af8b5e16d264ec031023212745738dbb1b96313628a8c4c992f) (ReplayFast.packedGroup 6 0xfba081c00f096e12f46dc82fd02b104061398357001e1c547f88077023232bc07dc2e902a903e62318357057d03d66e3803f04061d246e580c98e36163c274827306ae2c7c1e58dc7146a374426d8db9017a371410180f5018e069a05ecdb90356188a030cdc1030a36ea02fc0611b860d5c31e845307ce0f441f183db1b0a37246e78dc702da01dc1b680c90e223d8c7b580ff01f236fc02f8dc1011224d43d080bd1b72031c07d405f81fe114c007842914820ba46dc81590f4212dc02f83ae81f3169431240c986ae0a5c14882951b8a37046df82eb08523dac38883e71b0a05b403b40bd80ca019c5f68d8480eb0a542d288f680c302f42d18dc90b4a36fc1f38d850b220f8c1ed8dcf1b8e00fc1b6816d019201d46dc871100ce3d8c030805f076102f6229863d09c9026617e80988177003c25b8156811f0dcc2228f630762165c6df8591145212dc0318feb0106003c0478dc10bb602ec6e18287041a06ec111831d06563c1c6dd40bb801e0d5c38e81ab016f055c6dc408f86e611147b185b307610186080835280bf022c6e5844118fd003e018808f1b92003c21b89b2801f02dc0078dd3024e02ec6e880bd02de03e46df808f1b9201846dc805f04f6008c014803b126236146e1872d02061e943d38f370e3604640a280768207023c6e480f91b7e00a4011800f1ba602ec6e889311b8600ec6c28a510b2201846dc827b00be05bc05b80bd024e1cb40d58dc5060218e422f80df006228a41d78dcb06da0ffc6e384210365003e05b80bb1ba2040c6e1816f00c236e407c8dbf017a09ec0478dc90b2e003c5fa4103811e372407c8dbf0176374405b8023005200ec7798d850846373205bc16f01f236fc0478dc900c236e413d80b7033a374c2cb800f1b8a0a241478dc31b8231241298dcd0eb21e9c6628bdd1b963abc6e340b781ba05bc07c8dbf017637440478dc900c236e408180b701d60d5c6e68dc302260a2c14281511ba6370439d8597192106760b780f91b7e01846dc827b02060a5c1488dc51b8206ac1798c7a829b045c1f48d8481f3053407c828d1b82020413d82871b860d5c0308db9052637140d58c43189d03e60a680611b72037405d8dd1011e37240ce84b701f106760a682871b860d5c0308db9052637140d5828d1b82020413d8103005e3f94174820e829b05bc0478dc900c236e4081802f007636143a28591076a1e8c2d3820b05d205840a6416f811e37240308db9097a373c25b80bb1ba215642a540f9897a331c6e740f788ae152205ec0230052038407580df08a2373205dc02f017636fc05e829301ee0ba410540f7817636fc05e829300c236e40d6808f1b92130c07c8dbb04f6040c07b8fe50102052e6e0833716d903de017814a817b02ec6df802f1b8a03dc05e83571b860a1c0a5c19d0197164410640bd9b8a023c6e4810300c236e407b81ad098609ec7f28127017902ee05d80cb1b86023c6e4814b1ba6165c0b780611b7206b4261827b020606746258fe482df023c6e480611b72040c14282891b823714179825b0ed5052e0658dc300c236e40d6808f1b92130c13d8103051616c40938fe505e62fd2093c03101061e2a065cbfd06ae01846dc827b035a032a07cc0f9024d046e21d8cac81f3052c6e9811b1b7e01846dc81a504f600a414585b102de03e40658d8482df052c6e980611b72069403f808f1b92017c13d843708b2117c8588dcb1ba21e9c1b984c3075d049e0308db9023636fc1778dc3024e023c6e4802300520a7c1fd8dc2824f0d5c0a58dd3023636fc030816f123a36e40478dc901ba0a5c1488dc51b820bcc0938447087637446e68551200a12747fe414b823636fc0308db9034a023c6e4827b0b2e1124181838f1b860d5c10282f3029637121c7c30301ba023c6e4811b1b7e165c0308db9050a0a246e08dc50382310417988ed096e12f41028dd11b9e03ac1c74303811e372408d8dbf0b2e01846dc830305de0672181c0611b72046c6df82ef0409084e7cc8dca840b023c6e4844900c236e40d2827b00fe017c85887a7203e3cdc08d8dbf0b2e08120cec08f1b9201846dc8103004600a407080eb01be3734228844d1ba21cbc6e5411b805e0c0c08d83571a7a370a08dc16f0606046c0308db9033a0a341498dc11b8a0bb4093419d86061d1208dc08f1b9201840118029005e10dc22484471ba6374414a821301be0b3408d849d03390c0e0b7808f1b9201840118029005e0c0c14983d91b86082c17482cd023612741fd8437088e037c0ce8dd087f701846dc81a500fe09ec7c38bfc87b30d84181c06102de2474017830306ae370c20282cd06110c0e6e285a51ba603dc0478dc90892049c6e08303063a2db21c7c54f0aae3732181c0611b7201fc0d2827b00be1fb2093c0611b7201fc0d2827b00be049a14fc437087616d2088c44f1b9902ee03082ef1b71023e04780611b72044405d414b85120a3c6e18dc106ae2fba088c5ab0221044e0308db9004600a43cb81011b8a18bc1798dbe82230a0c0188111025201846dc80230052118c07581131ba2132c01d8d85195e052c06381ab1b8a21d46e183cb1b8e413c38d858f040611a420383fd081d080e31686310602374a0d3c03f01d61d245f38468829700c408881290226374426580610076361465780eb096e36e4081811598de))) (q (q (ReplayFast.packedGroup 6 0x371c1c989aa811f01d402d828d1b8202041498dc5052a374c1378357007636141e883db1b92371c224836d007e01cc5258711035e3d8c0478dd1075e372c2ae84b701ed02ee01e82390e9d01d603480751b9a3e2c6e580ed01763722076c075050502ee03a8dcd00d202ec6e88451147a037c6e0805f022102ee220808300ea373402d83570076361402f8dd304ee06747d58a4b0b2200f4089407580b601d46e480bb0b2216946e9827701d718c40758357007636145fb8037000e00fc01e86f91b8e36f43d2858d03963dec0fa8237053903ae318843b06ae1efa05dc0751b92016c14c803b1b0a33246de803d17ee1c647bd80ed041a069c47b409984e206ca03ac05b06ae00ec6c285ab1466053c6de8dd1007a10f403a8dd30c62041a03ac5ab08ba23da02dcdc300ea02646e6805b1b7e0a1c2d5815080b702646e68dc300ea01ac02d803b1b0a02ec6de80eb1b82094c7b5871101de04a46e5808b01be0a2c1448dd31b8a10fc3ed4129817636f40758dc11b86016c1298f6b0e2203bc04c8dcd00ea01ac01d8d8508721f6c6e2828901be22ac2d181119ba6176c45940ef813237346e1803b1b0a10dc3ed8bf481d702646e68dc300ea01ac01d8d850e0e03bc40f84550c5a371c6e5803f0e9102ee04c8dcd1b8601d4035805b01761c447b581bf19c237046e9845d0e0d02ee01d8d85007a2fda04ccdc307a201d66e4807500be374c04c8dbf07b6371c1b680ba8187182440b409980ea017c6e9809900d20a1c15e862f0e0e1864043808b1b8236ec6e585db11fe0cac5fa40bb88921d2c50c81c11b7a216c6e040758132372402d8dcd0176372c03a8dc101121c1c3178dbf00ce36e401d8d851666324c38440759b92016c01d8d851b9a02ec6e58f990f4a3cdc03a82531b7d01d610a8dc900b600ec6c28dcd0176372c04c8069050e0af403a862f0c32374c043827d0bb636ec384817911fd02ee6e680bb0132022c3178dbf1b92016c0618dd301d623546e040eb887600ec6c280eb04f23392077c28510f502ee04c808b0c5e36fc6e68dc90c7e030c6e940999b92044402d8099017636fa061c28101dd02ee06e80db01ae0d846e2827f16861d643d380bb1ba603bc6e680c3181d03be01d8d8501d62d0205dc03b1b0a017c22c82131b99026605d86d9142a16946e980bb055208dc02d80991b9a03bc5fa4099886e037406d80d7018611346e880991b9503be01d8d8501de303a05dc05b086e037401d8d850f560abc6e986471b9a03ac39c880519a636fc0948dbd007a200c5fb87111ec63e646e5845701763742094ccd1115a16f4589411180b6372401d8d85194a328c0888dcd02521eac22c8dcb1f321e9c38d8bf7007a36f412f8366825310dc6e4803b1b0a016c0888dcd01d61ce44028ca51946374c6698dbf0252372c22b8dd10442370412a8366825310dc6e4805b007636140888dcd01d6201439c8dd319a636fc6528ca307da118407786450c861b6a088c05b086e037406d80d700be191c061844d1ba60abc6e88dcb046e02646df81111b7a216c6e085db0e4902661b9803b1b0a02ec1db879f0f463efc2d3812905d205bc04c8c268253101459382f08177130c05d411186e6286205dc0bb1b71041e3df8bf680b704446df805b0c7e191c6e98dcd0502165c6e4806b02521c1c1b081068253116c22a8dd11b96020c111405b822236fc02d87ab055e374c14482850b2e3724083cdc11b8a00ec6c283d11b9a10fc0f0405b822236fc2c8803b1b0a017415182051b9a03ac10f8dc900d60f2c6e3803f00b6370404082790382088c6e8845b01be021c016808b1b7604a46e584db08720dbc0838db884470f2c6e383d51b9e00ec6c285a91821016e1e5806b0076003c128870700b60ee41de88a31d9d087e0888dbf0b22165c3108dd283c31f0c3ed41bd837a00f45fb81e10ac61c62102c05f1ba6165c63f41118b220a1c6688cd51ac604446e68647055e09ac30385d107c63bda088c59119aa37041028dd3050e23dc0888dc9007636141108dd1043e115c6e585db19a236f46b187c705522a0453585cb1ec9081631f862082230a1c0a88110840701a40338361060907560ea820c8377307c6dc414d806a0ddc1bf814d1b8d06ce11c829c829b2f146e5411788761d4a031cdc91b7e09cc03180eb086e003c1508dd308b2117c6e58dd101060dcc08b901f0e3a3eb479b87111f520ebc51f84b905d205346e74117801e06b46dc803b0176361451487a50f4e3cdc38d80fb022d069e6e984591b96117c6e88373010606ec03180eb086e003c65081fd0396074c6de8dc104e208e40ce901f1f5a14443b18fa9192a0ebc1d885dd147e130425f84c30c3a36e41938c34833b1f9c0b7c1ad035e30e20a8c15108ba0fdc638414f88b6053c143815181fa23da0a7c3d508b632946518dc302a204a425b84db048636e465780e90e223de4107820d05d20a4c0a781ab1b890546075803306d60ddc1bf8dc71b9610e466a88371b82374c3188730822733246de410381a233246de81510e223d8c0688cc91b7a054438c8f7b01c2034c066816f0206044c6e28dc304ea41c4314416f81a233246de81510e36163c02f8dcd087628a41d78dcb06d6034c068862501c2034c3168469080e0ffa0a8c03d024f03840394113852a01a425c8dd108be) (ReplayFast.packedGroup 6 0x60038db9007636140b0800300161c647bd87111ec6001c6dc81a51b7600040098dbf001a370c0028cad007a0bdc17f803f1b92003c6de814b000a038404c862d0c62326c6e9400f800a32b406880cf019a003c6528ca3039600dc6e380cb022d00fe0028cad000e36e40d68dd1034a36ec01d8d85194a328c0a783bf0b7100f60028003000e36e40d28dbb0002004c6df800d1b86038401d8d85001e00f46e08c291e2a36f201ec1b10309000e00080131b7e016c0038db9000a038401d8d8500ba3d64001803d07f236f4174803e80b7003c040807f1b8236ec19b8f06802700ec6c280071b720584000800b0e223dac7bc80071b72001400781b114821df4030400b800a038401d8be0800300143d6800501c200ec6c2805d000e36e46e281ab00163eb47f8871d0e2200046df82f302310006000803b1b0a004c01e8dbd007f072c00280d10415004e0038db91b8a06ac01d8d8500ba00140708319001737140038db9000a033c01d8d85001e0204041800b1b82372c0098dbd039a294c6e3803f0e223de40b087e0807f001401d8d85016e32b2009cdc5007636140038db902c200ec6c2800b000e36e40d5800501c20bb402f40019b8a004c6df803f00b6371c00780811b82074c0418dcb000a033c5298dbd0016000417480071b7206ac070803b1b0a017c65780630e223de448d84b7079237243b58dd10ab203da031c03b1b0a049c002405f82923d1c037405b807e002c0038db90356001465682e9000e36e401d8d8500b63de40b0814880b700ec6c28711016d00fe0038db9035600ec6c282e9001a3e1c6e1403783960dea009c00703fa0c12003c00501fa01dc0038dc909b637442678dcf007636146e180371b7e001407081010f66004c6e6843d08ce11b41e58cb30c62371c6e58dd3016e168c064401381fe0012003cdc3006e36fc1398077096e001c3888f631ed600fc02f820100260eca01fc077096e001c3888f631b8600dc6df82731ed6003c6e6843b075e004c07d81fe800f003c0aa803b1b0a370c01b8dbf00ee12dc00280e105d2001c6e884cd0b5d001e139803b1b0a00142238cad17ee046400387d10eb100de6e18077096e001407080cd0076361402e800f02aa1abc17e82fb1b8a09d401f8dc9006e1c446028c031ba2111c0b78cad0e5a00045fb4037807e37246e1800f02aa0bec03b86af096e3294651805b0b22167c01b867b09aa374202dc00f02aa0bf46e2800501a233246de805b1b9e40fc6e886e3135e374a02dc03b1b0a00f400281031ba601a4656403f807636146e1800f02aa0bf46e282fb00ee1abc174800501c2034406684cf09b6373c6e8816d02de3014388878d0536318a01bc4471ec60ed2006c0fd000b003c0028dc9001a00dc22d8dd1035a36e401f8156806f00340478dcd000a372403580371b7e016c01d8d85017636e40d581a5035a37146dd8dd1194e021c3c48dc11ba618c403a80630e7d01d60028dc9006e36fc00680bb1b7206ac6e2806b194e370403a87111ed6290205dc03f00ef003c0ab407580763614074805a807f00146e483c1007e3714006808f1b9a00146e4803b1b0a016c01b8dbf06ae01d46dc81ad1ba2132c6e78caf00ee0f2c07a4075811e373403a80051b9200dc6df805b06ae00ec6c284cf09b6373c6e8816d0e6e04046e587b308ce0f2c659403f801a00146e481ab035e06ea006c08f1b9a01d40028dc900d6016c01b8dbf04e600ec6c283570176370405e8dc7007e02dc5258711010600347b58dcb03fe115465382eb1b8902f600283cb1b9102ee03a805b006e36fc139803b1b0a0d5c02e80811f5a00ec6c2805b006e36fc0478dcd0e2a02dc6e380051b920f2408040b7807e2fda047c00518fd01d60028dc9050602dc6e8805b006e36fc13983570076361403a808f017a37140028dc900d610fc21c8dd31b96022c3c440b780b600dc6df827306ae00ec6c28075011e02f46e280051b9201ac21e844b088637346e98dcb052e3e2a047c0051b92023c6e8843d079d023e0028dc909960f3c01d8d85018e00146e4805b006e36fc21c8dcb01f22c7a03ac0051b9201ac01d8d8500b600dc6df800f02aa055c17484db1ba210f422584431b9a374c6e58f8b052237042148f6b0e221ff41e3406385d2003c0a28c3280bf165c02f4005800a373402d80371b7e09cc01d8d8506ae2d0402fc05f1ba500161d6805b006e36fc139803b1b0a0d5c21180630876374c672859100ea3704044829101be019c6dc808f106a017438e8fad14961cb43888ff1000a01dc0a381fe811f06ac0478dc480eb00dc6df803b1b0a016c139843b06ae33942c884231ba60eb4031807511ba3712047c00f194a328c0d281ad1b763744180863b0c72066c36d4075806e36fc0e08081087600ec6c2805b04e60d5c02e800f00ea3eb43968ff1096e07fc17980b680eb10ec01d8d8500b600dc6df8273001e06ac6dc807503fe1d647b587110fe6001c0ab84b70fa101d601b82eb1b7d01a601d80ef1b0900de03a82951ba6016c0478dcd0c6210fc1468dc101020a4c6e2826f01aa01a41ab803b1b0a02ec6de81cb01d6372401b8dd1029e0f0462740378076361402e800f035e316438e80370f5e0532075c03b1b0a03ac2c880ed01df2e245fb40ed9abe072c034803b1b0a003c01b803f006a)) (q (ReplayFast.packedGroup 6 0x25e41c3858d0b9e06cc780853f03ea097c1b4834f0dd220b43eb83731141038606c8503004d036e06c80270a06227401386f11dea1a94335802301b207741268531028625e42c685e903e2036a011c0d9004e1bc40118017113a0d4c77a866b036a04e46a740d9804e03841ab80d881c3227401386f10046005c2828ef50cda06d409d82e281b7009c378884f109a2a9c42940d99dee33f2035c31715010136140829a804f22ec41d83e704060f6444e883b004e22ec1f1848300ce01941e78003036a17441dc83c8804f22741ec88bb01b6009c07088a10b820e042e583f5111a08bc29885351126215c1ff848f116a17d406d80d900d6019c03288af0c4a15b430783f1057a01347428daf1cb2233474184b902e606a42328114845f0fd437b824d01b2033c035806700ca005c012897902d6162c2c48879015e08bc3e383eb022e13e468743f5849a0fbe30283ec81c322ec1ec889d01c20f3e4f583ce81c315ec346824d114e17442b480e1111a20ec2fc83ef0afa175c18a8813110a25c4509889887df01ac032838707120fac27f889287db14cc4c743738b0a0dcc2fc890c87cf0c5444243d990fe285c45d43cf910a0c5441d43c98046005c0da813a878f102428c43bf826a22c433c8b4883e31bd41268017004a07c419b81f4877b0d140c741f1802e00941de81f0871f0e3c17243bd849a005c01287ff1a390ee637b824d0046005c5d38531073a04e44bc88590cf2162c76d43b78a0a3bda1d8c7dd012a1fba0d9c3db03650e3e33c8d4e870317044534303826a0c0a1bfc5eb1d410dde1ee83de86e717cc2fa890486df17e42b488a886db04d44758b4886af141444e43538a02227219bc60312f10cce298882a865b15a42be432b8d0233aa02ec7d50fbe1dfc37e870300b90c9e4f9834916050c761a1834513e90c66583834b14110c0e29c83d6852b0a5431942ff918631dc24242fb882e29ea021c23700850bde437861110e50bce29781da85e31abc2718d250ce219e404042d78d021a0c61542d589fe14c41eb40818d8222da03bc08100ed07ee1c081fa82331dbc08c8de30826395215fc60900fd072e0e5879a857b149c2b6860f0eb50ae62418520856b0d141a08a0682c714bc4ed411582c60452150c16102be365214fce0102ce366a060c0c11e5a0c1a14ec4eb0c9d09ce1398c008537038c5a042978a822dda14ac4110812177a149c68b0f390a461a089e8851f1984296852b145d0a36050894d024a2622145c28b051a266c2758992851b13b42788bc0851726445d984ef17750a265cb8000850b0a1460485fd167d0a162fd85f916490a0e24c813884ff1a042f98a5684fb1a043ba427b986217bc5f9427981aa0b2c3578f3517a509de24a814284eb09d451d8121023e2dd213ac9b7129e04944c542738a5e291a138ce93198109be2f98b6884b72fc42f58bf284ab19b433286730cf20762129cce706820d245114251943627f450d834516a9091e1a88ec8830b17e40c242438a4a2ed211ec5f3168906462988190818714cc06141c79e06071a11cc5371719088e1548b0c844313d45d0421f8c062402109c6ef134503be0cf80ee842312545ab420b805a10ba102c6930d61080616688c883ff17b43e541838bda060a0fec69b05a90786295842483a71a143a141c18d1a233a0dfc0f100a506ee3358d5a836714c428086ef0ac906be099812d083106b6299860508f214320a5c6f1029506ae1f383e10ed1069e1498210834b0d4448340b98c2602e20cecdb102ce387a0cdc68311f1064628083e4831f14a40ba82b8830b14ac3af40b78d0602da0bcc3c10d56125426e416f8c1223d20b5c6891a3505962f582d682bb0574635861718d90576308861318d1055630989c882a30bf40c340b9817218ca02fc61300bd053e29b83cc822f045c11e8dda829b0c24185829303a9052e2518eda809b0fc402685de80fb0b0403e4149857620020a2c53f1ba904a65e6886702a632da093c34b068a2c6208dcdab081a36a208cc76f1c9d045e046823d1c5e091c71e4113803a00bc09d4111826204ac20c41079292041c09081251309041e4d8811f16dd02c607880b0820b1bdc47a41038c221e12080c219007d03fe08786e081f71784676832c81f30b040fd854481ef0d1447d818e81eb042c0c040ef81e203b602780ac81d716ec3068d448187197433380c281d300bc00d81f481c318043798e96819721c417240c9871234d2063cb110f8d02f61608edb174607a40a980348177194c29688f8816f14b409088f88143028409081231409028651c811f16e5020669c808109e2304a04ccb7b1839023e045845701bd020e3688368810334e461f407f88f23ae203bc9c509ee26b203aced50a9d01be3358679061101a672f8db702ba3892031c6870d521bc477b89ff06120da40c88881164101865a6810480bf17cc2b4863307ea15f202ec2b50bda0d240ef8333043217640c582de80b712545ad403f8bd6028201ec399166d00ee30383de806f0d0c5aa4013891a0e2429584a4801f07a409b82e4801b29242968c228017149461140078c12209a002c6770cd20c1a001c91102ca05b40b540018002001407e8b2f1b8500060038db9000a038401d8d850002031c6568c1b0006372401d8d85087a10fc6e88dd30b6e053a001c11b0009) (q (ReplayFast.packedGroup 6 0xdf2175c64305de0bac7244643991639e20c7c345031d18fe018801f027518f63ca82e6837303440dc4059838e0da202bc05700b20b9a31dc67707090fc61f88ab88c73150461e454f8a9e0d7e06e835e8b133b6c17180551d75062e2c5858903163b6a2f7c9df068a2a921ebc6c50bde14a451342b98a620f5c0a18b091a9a0ae2319c5290a4a27ea314c52513ad189e29489da817702ec66c46258caa12a22f7c5ef12f51476044808517790cbe0f5832f1a0a3b6c1c983a106790e3e2b587d71002349c15887ce8197078c06542cf859e08a407ac0f5067d0db616a855d03c60e3a1abc5f10bde25b2067c60d0712033a1a9c51d002104ce57085f315d9026e04d836d0dba0e5c1a9412d826604b41c041358ed20d5c003409b903a04d404d836c851b14c45d440a1851a02844da45b58cda155c1dd833c877f14b42da411b8a76046a17fc2ff0dba0efa25fc343097d0cb62f9832c85af19fc16b46238d0a244a05dc64b017503e634680f88c3b0b045eb435b97220d6a27dc5270eb50b462f982d083331de40cc435386a6152206dc0db09f61b920acc80712de05622f0c5e106960d0c5104615868a279a2f0cb17068a27c217fc6dd05fd177e2ef84eb09e2267a2efc99d09de2f622eec55d10b10f2634684951a0e084409783c88bb714942948a0c8bb318443fb882d15e618d22acc6dd0ab116f6522852f17fd15761cf8391081206cc5964497879a0f5c24b840889972dcc1a08bde88df11bc2ae43bf826a0efc5a481ef099516e654b831512cd16de0ac88070932353a0c7c4910a82063a0bcc4f502f116d62958940853b0a7460c84f11379145628a89e5068627da2d5c5ab146e14ac51545ab8a5a14bc5f844c1898216aa2d9c9dd0a5e2ac22d8c5eb149d16be1a283f48b5b2fec2f78c468b572fcc2978a3888a7114c31345a989ea2e7a2d1c39f00aa0f5a2cec09502ea32a225cc6930971165e4b083151521163e2c789ef068a2c522c7c34b0686287a272c9d30696296a26dc4db09c906061ba82c30301158e2378aa08abb27541a58a5c8ab304d41b682e3073e0e4419e45578cf20b1c2ba45499db60b9c098833c8a8b01941724521867a0194171416382c62aba28dcedb05c603a459c451989e228c228ac34b068a2bd2288c511174a14bc50645118a5a14ac50544758a4a11d2286c9d10a5e29d227bcab50a5e277a272c9cf0692296226dc3470696274225cc6950d2e2efa1b2c36502fd116e22d8266893b127425c44cf81e209a2265c1e703650a4e304829287b31a2c1ec431389960c4c3f544cd88120b8a265cc8d14e1130e34886e6897b27841a58a6c88a314b42284327864e12f41a58a04898314b42958a2c897f0d2c1a389f688df0d141a189ce8403237c100427b99aa11ba12dc25b0bea09ea251c4a318ce17bc60644bd85a60d1c19344b995fe0d0c1a58b59002a2802251c5eb0bea302a24ec34706820d2458a801513dd121e4e18c20890b2da41f88a808817320420586e6890313ac278895c88eb2aac29789d6829b19a433b866f0cea1a244c1814c88e72a0c18b896688e329fc1a08aa288df0834143826688db3a345364469862e29d20a9c1530299119e092895288cb054c187445d963e10b222dc66304d11166240847101bd115e249810c88ab115460a84ef1361115627884eb137511461a481250335113e019801f03e9113659083048897217c182444794fe0c5c4b1444593060c12221c4d312c110ee21d834706822972220c2c10f8e2c4c183443f8bda29aa21ec767062e0a5a21dca730686296221cc0d30a9910be0ab830888531acc013c02712c1109606281c6884711d424380de88431f94690420b803e082a20cc2c102ae04241714409826e102220bc5390cea06bc1f241a9859206a2208c2c906b206a60d4886c881b14e433c82cb073e23ca204c12f006902de24680b6880f1ab4164835911b621b2100c20111d1101624d83c887ff042c09d40678366019a1fdcf17037109de279827687f317b44fc40b5868602d21fbc21903fd0fd60ba852907e9036630880d887eb12d43bf8f5082e714cc0b9418183021c9a1f3c7d50ba61e121ecc4950791062e33c81428233062c3954023823205840118d290812104c6c7409b80b2026a0c0c18101ea03a45f542f1836e037a00bc01705e1020600b808084f3005c13c41af802e06ba065c0170195023e00b808e817b005c05e40ff802e03fa1e7c01708310f2600b851a8223005c0884129802e04a207cc01701f10dee00b837a8773005c2374395802e232a1c0c01711e1066600b819886e7005c4c0435b802e0d6a0bfc01702fd0d5e00b890e86a7005c460407d802e01f219ec01710e10bfe00b88328597005c16542bd802e0cf214dc0170ff1082e00b820a8503005c653424d802e2022117c0171d55080e00b8eac81bf005c06f41f1802e11ca01ac017006906ce00b8e8e83532c8418441738c1225e208dc16f044d027e362838901c21944329809f1ab904563048c7881c3061466140db8c1202a413540d98e1a17cc5b38634819f0fc417f4067872a053a032c01702622222013cae5062e29f2012c8c702ad008e08d8d8c802f009c00b889d004614140a5401783ba009c378824d019e019c0328017004a036401180db01c23bd4001866b0d1e04d40dc85310286) (ReplayFast.packedGroup 6 0x259a198c25b09e2259c2f585f51351092609b836f008e172c0bd83310491055625c851502a9092617f83830cfe11d4100c929096a13c42e98248808f0dbc09b8689008e0e7429884ff17522e9c78588590b8219ac33a86790932100c09c801d0401100e023839d10b219d401d85cb06de100c06e8cdd05e20a1c3fa4403808e0dde1ce88590cea020c1ef4047808e0d841bb8137008e0aa414c8403149a112c05f84c182ca094a201c36f0b820e5a1bbc04705320dbc09b837706b20a442e58383098223ba1bbc04706de04dc2e583830a8a0cc616486190d76100c186c02f0619011e1b78689008e1524303833104ce242c2da88fd0ae60dda2dac0110abe06dc69b40478dee0dbc2a486070662099c136804705c205ac0df80e50b5700ec2b988fc8a93172c1b78137070605ec1ac85458522112a28ac61109710cc637b83308a1703945a844c18b56059426044e38d7e0b241ac859b074e19a443b43a785920d6430c84030675061e0c3829111dd061e1d38186897f0f7c23fcb0f00090a4628a84bf06920a42225c47511dd0e9e1d385f11aed061e1d38317030d00de4858010802b005401b43fd86b223f21ebcb6d11fa0c1a1d4c67f0d2233a21d2c6df12510e5e30c886d19aa112a127c6af049e2e8a0dfc1bf04d9066630385390d121afc0cc436587420e4c0bf41998fa62e64096839707520d94114826706c6066201bc909006d0dfe1ed8d72825b14e401d812d13710df630385730702028c4964037806e2bea1b7c13706250d5e1d28a7a85ff0b5c27882ff06920d1c4f642ff95f20d2c4fd42d785ae0d241a3893a85af25ac1a5893c851f2a041a4847f150104de19783750b82172c3e3813700f60b5c285828e85af19dc2b885730a890a3e09b82ff036a18b42dc424992ca25444b189670202255a09bc7c7026d061e1ab8976826f0dd403d86b3009e18141cd8c74809f013c0c38edb05ce19e409b846f049211d4147811d0cfe12c430d871f0f760b5c545862515110b5e47784e90cfe0c541a88fcd0a7e245c4ad829b92b20dbc4b1413785ce04dc2a4428f8bf217ec52f424988de19fc55083d715220fd44ee4187809e0924348847508de3b6c17382030cda0b1416385cb01660a6c1c18cd909d2061c02485b509c614fc1fe83d11f9a0df41a8861a849312544318221073a13d409b83810bc1013e027837f0492049c16b8285051e145c36386ea84930dfc0278edb058a19e42ee8263050a049c55482490d022b92124c24917960d442a18fce86ff013c2ea828f024e17042e5837e8bab175476d43d794ce17f4558404f809e0f5c2cb863d05ce04743288475002719fc25887bb0d620c542ad8a8b0516004c54646b192b62edc4ae46518bf217ec35843d7809e1a4433f8edb058a19e42ee859702c618f41eb8513101a1be435b463d8c360c641a286dc87af19e416285dd0ca1013e76d85c10b96175431e82e7003e013c073840107ad175633b82c7058a0a6c1ef86d90cf20f142f082a108120f541c2ced50baa0e12375c9e315a62b1c421896886f7185c37541fb82560b0434681e300ca0dec0fd86e48c87081c47441338c8604ca37fc52f02f91bf6346876c80db05a403682688df31b0456e43e787ce349a379ca63176e2982065c0cb00690c8635e87e90a260c841928e9e8c5b07e43168383153e2b5c532867f068612cc320810115b11b8e27889a08a3314644a246e1981a17e462f46dd862a24e234fc9db0c2b0d1454f431986320d0c30a44b98cfe1fea1bfc4b915de2bac54c8aa915a62b1c578856d05761234341837e841f083c6af8b5c8c372a1c18a895686db13fc1b682a100660b14007436f87120dba2cec28b0b3a336430d83451415186e0708cd9068a28322cec5f90be62ec2007c00f1db6078c0b644b989722f0434f8bd089731a843518c4487af0e0c25c846f07ae167430d46c1959213bc4af459d8b3a13bc275c4eb12b516764ec8acf155a167454e46298a5218a2358c55b12d91aae09b83d881ef14a407b44e18a82127a226c03501fe042427043d78cfe336435b85ab0a4a203c1eb42898512381a033c13700ce102219dc44d06751a9649184ef10a911ee300847b07322952326c3890c9a0322312c3890c4a03222abc66d0782155a34ac39108111a4e4e58611139916ee2dd8b470be62cfa331c4f900810a8609b864a853f0a8414f46619c9a05846d3465d9afe365a31dc6790c75194e5c582668ca317ec2fc8b1a8c9f17ec4d3464b8366177208bcb8f02c2045a0bec68102f9191e75883ea8c8b14944a140b98d3202e22dec5bd0bee17d42f98b1c8b7b16f459e85fd180d16f62fc85fb164516ee2fb85fb18c909ce2de827302ca098a2dacb8509c1152676d82e70f8e16d427a879483c3224445288b303c2225218ec54903c607a42904127863a049c512437986f233622bac46101bd0f3e35583cf0b7500c676e85750062029206ec0dd01a60aba0d2c96312ce255c4b481a512a9101648a84050069103e2078bc71c310f0e1e184608c8717b42f58ae28bc30f3436c83de829b15bc0a6455b862a2a221bcc5e10f8a158a02bc05701160de40b6437d86fa2552266cf1119a20da21bec02315110cf65c887cc829f053c5d781b282db0cf4266404d86fa05b40b08e531cba01346f3437d82da058471b42ef8ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x26643eb85d881070c4c009804703ba17e401b85c50906077402781e319de07a41228bcf0c9618341a78a8b00ba265c2788f0e80bb322413887d4809f060418c40478a5e274a01dc05d1a4d00de0ed8a94803b15040514015871212a2009c013002a00dc3e38428802700ec3e3801d0026364453d403f8ab6256201dc03b06ea0074009869e8077004c1ab401d806e1f1c01f8013003a00ec0b1867f15b6144c25a87f70ba62b642b5804704f900fe53a831712b100ee2f685f9156900de0098810803b17140098015006e00ec3e3803f1aa6058c53d89db155e2b5c00e8ada807f088c04e821e807700dc1898083002a1acc2e840378026005433f804f0f8e058c01b84b10e3e0bec6448ad6803b19fc28987f70a2e196c28f832b0c46104c0ca4013802a007437b867f0d22004c18b8d5312b224e44b383490a5e144c2ec8d768027004c3e38691003a005421486f70cfe039401d809f131225fc49e852f150217643f48513007e03b204fc0e50d2205fc5418a751a1620344098a810fd21c342b58047055900ee00987c7002a10a400e80e5005e254c49484f1150629d404f844a803b004c00e87c7002a00ec07783a7052103be214803700761714077831712c625444ac89390ad2077c37f40ef81de254c0bfc4ef14f103be28688ee815b1204494403b805e00ea00ec223043e2f3c0db8359015a007447e403b92521a44214803700760bfc16b80e108d100ee494844b09e20efc2e2867f053500be27f85310d5e09dc1088a69072204e401780290212113413c854705e1004e0bf80ef0dee005418985971db60b9c1ba8679058a047430d803b002614c4150885901ae15441bf40138d661a442dc85f308ea004c1a286dd0b3905fe35980ef002a1742077c04f043e03bc1738312809f0c4c359807b06ea013a0a7c3a3029d05563408b80825b17cc55340b789da02da081c41902b500de01b85f90bf62bda078c9270cea06bc20b83dd169103b649e834512f903962fc826e8147124427d409d979e3b5407882808107087c07782e680d7091430683f880a703bc13640478c220a5201fca810c3208540818485064500ee27c8556806f25d432784d8802b170401f8037073a00543038199025a00ac042892c802b00fc0da8037073a15e4360803f036a172c09b8821002900de01b83610d6600fc041836f006e172c310835906ba0d3c303809d0d12099c029821519aa0a041e583db036a00ec04c8077090e184c357888b03b2242c23084d5037500ee09b8d0b101a1e0454f877b11a62a0201bc03f0106181c01b80a300760aa414c81370cfe07e40238099090e184c49485b109e218d44d289a113820c843fb4047810600ec154803f0c0e00dc0fc80a305320dbc09b8d0b101a204c3dc870d097e0e1c07280470d22336403584ab1a2e0b6c540816516f903961b7803b0106181c09b803f014600dc25f839307420e1c685880d0f7207e415186890d5e242c0088929094a122c0ec826b010a0b2c0ea8306806f1a2401b86a6814709241b7403b807e020c3038267026e2e4c13680a30d6606d42e58cd506de1884072869100ee1adc40687b9125200142bb803a81cb0394303809d0d121abc076803b0726160c1e583db05960c3c00880810cf6089426a857481db1abc33b846506f90396114817f06ca15c401d4083807e06d409b85cb03f20e9400ac3830cfe342c00a8f2080d7197431a84ca808f1b0c12d84a31a2e16b410285eb17f100fe2e0803f073a0dbc041835906ba1a2407280470c0e0a9c01d8b0f0cea19bc33b86690ae60764496865301da006c11088e8808f04dc1b7808306b2172c1a7804700d5039609b803f073a0dbc0418359008e172c1a7805300d7063441681370d22257c205806a807f020c1b0803f06de020c02380990b96121c30986910cfa0d641a781370cfe0cc41288ce880a7181c2d58266807f0dbc04180470b9619f41ac81370cfe342c40687e900a6181c1338215149a112c12980bf007e11c2041c047071a05541ce80e509d2020a072c13702aa0e742e085cb008e1acc685880d06de06fc14c827301ca138c0c341bf8b820dbc12481550b960e7402381370d1206343038267007619d43378669037207620c6c67f02c6014a072c60708fe00ea041c0e5010623941e641558b82011c0df86b30a3201dc33e836f026e172c0c682490662080414c861502a9080604181b91daa09b45c9826701e21e8412a8ba2831b1acc03b86af0cfa19fc0c682ff0b3608020dfc5c1008e0dbc09b85cb149a112c10681bf05321304124c2c90c3233546b586af067506fe09b836f008e172c0df86070d1209b41b480e50d9203c469b420d95020d2452241bf9a1620343f4867d0706061c2258619064e0a3c10a803f0939014e1c182910a25011e1b78137008e13a4029835d037e0e745d38f0b10b2170433586750cf2126409c801d041a2d8a0dfc05306c20dbc02983590492181c13388fd0ae606fc01d4249826e0dbc02380530b960d641a78291070619fc23a86b51252144c278882d12ce32040bdcd771501014e02384e906de014c1ce85cb1e16216433586750cf200ec0bd80dd19ba0bc41438b6282f70ddc029c5c106de05ec1248607054e0a8c1cb823504d6194c029801d061b0f7c13d8004846b2db412a830d0469055649484f102aa) (ReplayFast.packedGroup 6 0x1b634886a516d62484277885080831ab477e82c10d1a162430e8987061216942cf87010219002637b87c703c607a477e868d0ba2133430182a919de2f3c24180091a86192c5a5835906ba2cec7ed817704d1002616085350256028c474400780061bdc00380410012180c67782a9036e014c23b85470c3e106c1e14009800e000c37b857b09f20024304853308f22d440db85470a3a014e06f83731585002600380030af613e402083c108e600240da801303ba020c3d8804b07d6118c168817a80831acc2bd85d10c060aa45e78483069e09140bd860d07f220c42614007800615ec003804119de2f3c0db835d01be11dc30f82448083000c37b8473001202b4076817a801317cc34886f702f606d42b585d90fae349c6ae81dd070e027400940078d661bdc2e8860305522f3c2418649069e183446e845f1e1e2c2405640038006180c003868d05823bf476d81e300120aa46778bcf0b8a005c01681a1033e3c0c3a6402d8d5e0b0476d81e31dfa18fc2c480bd1e220c2a00bc4f5092a0b0476d805502da1a5409483bb08723da43234009800633bc0018bcf06ba0d3c21182450c1a1b047874007800615ec6778bcf06ba0d3c3488007001224a41d280e11e1e18341228459155d00261ae86f50552180c24a86af0f2613d42118649200a13741e585790b521ca40094007979e0d3c360843d1051000e359857b0ba2000c1e080530f8e3bf40ee81e903c6047403380090052022c30e80170dca0f6c0034017819a3da406b802d075612241f584e903c100262bd86b30ba2000c0298efd0f8e07a40f1806701fe005c0048165025604d47588128801318243e381e303d23bf407f82c10d1a0f04356861d0c7e16242d080bd0082261c29f8b4d07ba0fa41f1859f16c20024366842a802f1f1c0f181e91dfa03fc03382c10d1a07741e084b70d5a16441748691015204ac29080f906d6095c36583d700da08cc11f83b30f4a3cdc497821d002e13a43e28ad8802f03fc00b812902a20d4a054c7c703c607a477e80ff05820f0430e863f0b12168405e80410a7e0d3c0674067878213d40bc812f08723ac47b4854d07d60e44767405380a60e942398d0b102602fc1d280a880a7019c359857b0ba2000c3c98179002615e41f0805301ae1532029c5390f3215e41c8839f0d5a13d424a87930d16105c1ca80a50d96031402940678d66000c2bd81dd0d22019c1d287c502f5019e5cd80831ac217441e0879302f2019c39480550af207dc1ed822d040e153480280f080cf16a43cc839f0d9a0b2c1ec400380061f1c0338472817f182406c817a815324a434880e1155d019e360843d1a16202c74985c902f5000e2bd86b30ba21ab4001868d058207a40f18efd00ce01dc28380a9025623a42cf807105c219ec24580bf0a7604d40fd860907b610ca05fc11d0d6601dc685880d0f7207e42538abc81530b0434686ad0b1218744c3810f0b3e01c4170867a80cf000c77e81e305821acc346857b0ba21ab4580812f11d208242d28c710b3e01c42a580a90c1214dc1cc84330812019c10583e3063e0bd415584350c7218c47e1823a815307740f481e31dfa2c0435686c10af6104405489031266039458240a988121a540d98384800707742bd86b30ba21ab411b8d610d82342c40680eb0a0e24a46558185155e182420880bf031214ec05481ab03460b84590800301de1d341b3830504d2082411a40eb8af61acc2e886ad1736020c6b0813301d61ca402a840d0c8607da075c3990a6e1824360803d078a0f541f1843d0cea19e40758435014e072a099c68b0af61acc2e886ad17361b04685880d0fae020c6b081dd1aa615fc2b38133081a23a4038843d0a960bd4414867b069e055c03741338af61acc2e886ad0d82354c348868102c610f4414834f03520632072c5ef0d221f1205fc241102a18242bd8133160a039405f41998c8a0c5c319418d8d6e203c12884b0830f15ec2c085850ad217cc3704037806e06d4408416587ba0f8c3b440ef970e3262051c667117d020e019878680d71b8c5ed403790221bdc03580370146027a035c811006e1a042bd85330dee01ac041831506261a341b886dd0bda16bc4ab816f0301020e27486f7006e14cc3598681062611e45a8837105162a2c0db853f0a8e17b4278835b127e263424783bc80d71a443408d0b101a01ac18a831306e2256c247838e80d7342c40986f70d2200dc2ed83710bda03b466c85b900d6020a076cd0b10163a4c3488c81138e0592072c6911a16336440980d904a5033e274882881470e6404e409f88f20e64199885905aa2d9478f842c813b1bdc74d885880d71824154847d00d500de2bd80371021020e27283150dba0d2c4a8403f8b8a33bc0dc8ed5084618ac1224037806e00fa027c4ff057100de01b83130bf2004c33f8315009e14c427f86dd107a168c297864b039e078c1718951023a0d2c434404f806e0c54027895b0bf2004c0ee83890b0a1f5c18a86970dee16e42ec8964809f00dc1898013062a013c041853109fe1b7441e85a30696192c0f189508107120c041824512ca033c4ad408388de0b0c28d404f862a004c0ee86dd05e62592023c5f902fa3b342b48389158100de0418313002607740238037009e078c0f4809d110e192a04ec6f703ba1a442fc85b915160e2407084f10b0a)) (q (ReplayFast.packedGroup 6 0x2bba06fc0f907ba1b2c5e440b5804a15ec2e8407180763bf4006812b160200943e382c1000615ec28380770ba21ab4474854b0a8616940388e891b661a4c0b089831cb5002e580800a801b00ec0128003016a003401d8efd018e02d41ff886d004a000c5f183451491003600680d4816b009401d8efd0f8e000c05a81e3002e011c06f841d01a9037e012800301b3278c1a28aa881ab1f1c0ee81db18b502d601d8efd025e00943e381dd018e0b04001857b03ea01146a485bb03a21864093841d015305f47668569070e02d447486ad18ad00ee0128003117a00ea046c359080e0e5a01dc025000600ec5424063871a0da201dc06301520094001803b0552180c5e781b5036e0d641ae808901be11dc122860d08be03940468b0904ea278c5778ac70a5a0fe43a381948077018c0128003022629bc0778aef00762aa2054c02500062a1401280030d0225a457885f30152018c0da89e3023e0d2406a8ac70a5a158425886fb0f76036424784a881b314b41c38389157224ac15f40d5836a00bc4f18ad3008e063c55440a9804a000c57885f312d229bc0ef834701aa2b1c0918add036a278c29680a881ab000c01280d500c606d44f1853114de2bc41a385f30a52036206ac06309d200940018a8515e217cc06a8ac709f22b4c2468451022706d44f140d589fe018e012800315b9011e16484110c320d643568cd50675009677b8505113e1aa40c9802480570b0406a8efd008e078c3e340258056009477b850307c60f74120876903f100ae012802b1dfa1f1c0f182c10d521bc412585c7008d00ae07b8a7b1dee13a4378824b00c6171c2e78ac915b62af456b8a9f091a17cc2b483410055018e35f8062821f1a6434d8acc81ab0b0406a805905ca03a4084c8e91e2210ba06ac2c10f8e3bf4098812b008a23a202cc113008f011c46f86d711d1011e4c18308804b1bc4354857b004a0b043e380e91626092c47440258b9e3bdc27e8059036203dc32f810901aa0d7479680df1dee171c1ea83e307d215ec32f81f30d521a1c21d81330436009410d86210af6152c230804718f2182c213810f12bd011e291853b008d04ce2bd82fa80b30e3402c40f78a063bda02cc65f037208c476a8ef707d215ec0f986f10d521a1c2e3824b0a06093402c802501ee043e08b8a6481ef04f44ad80f708ce24e206ac6f106d2035406e862e82130374084836101a904364ac838912b504260d8862e808f011c557406b80d6254207cc4c905f103de2bd81f312e601ac144405d8c2e1b0c02e8c8f07cd03c66a881b50cae281a077c94b0d5e0e9a076c2cd124903ae18d8735083d00960ab84930049018e164835900c621b2072c26904da07341fe40d58eca08aa062c66f018a3b742f1891e817f140477b409b836a00ba048c69b0a82149424f403b83be00ea044c2b516be0d2451240878c2633c202bcfc9065900ae0be82dd0335000e2bd800300ae00ac04480190052021406680d503ea21f404387c71a0604fc06b81b50026210404880011c0e0abc5cb40878006015c2bd8019005607d43e3809b00ae000c00c8029010e1a04067886d036a17ec09c8d07017d026e2bd800300ae006401581f50f8e026c02b40bf817e0c5c43088d9031e238205fc849108a063c41c409b91ce0c5c4254057800615ec02b809b0bd217ec06782c11dfa06d428d8f1f0dda0e6403f409b80ae1bdc001857b01360b0477e87c7009607740748b13017e13a435a81b50a363c7c07288e9130619ac1828143069e0d741c381f10b0a0ccc3ea853f0e1d03963e380c703ea074422782c10d5e125443b844101c3029421240bf800615ec04d82c100ae02fc2bd800300ae026c3e380c703ea074458986f700963bf416084ff05c221dc4c18305069e0d740f88a03066502fe0da851a8137015c37b80030d0215ec05f809b09d21ad40da82ff03e6033c49480ad002613c4299847900d615940db853f0a8e037c0cc817d093e159c2b4860d088e082458540bf80ae000c2bd809b036a07cc0098793017e0c5c0bf40bf836a033c16b806b0132076c0bd409b80ae000c0da80bf00ae06d404d83170a52274204dc0570006026c47781b505ad026e0da80998a5224e2035c1df12a5015e00180570bf610fa02bc0d70f8e15ec00180c71a92186458980e903ba1acc02b809b15fa01dc03586af068611041a7809d02fa0ea42b4860d01320f041e7409b8006035c06387c70af6352430c8efd023a1a0404d89db01ee2a7a05ac8770d9a143a02bc0d70f8e15ec00180c71a9218640ee8efd023a1a44685880d0fae1ee42bf865500ae02742538a61016a2a6a02bc00301360384362805681c315ec1bc40d983be01b43e480a881af29ec18b895e819f296418b8950817f136c47740bd8bf617cc53640a98d020e2a04ec5251579020e4c3810911d101b62fd82b680af189c582402d8f8e078c77e80550c95001e33986651729000e359857b0006001c34682c10f8e07740f481e300da1abc0da802d0b8a010413b864b02f20e1c02b89330a7e161434887d51d261ba41a783070022167c127402d836a1f1c0f181e90ba233bc325802c80db001c3e380030dee3bf40f181e903ba0b04359857b00121ab42e28411036a010432580d7130615441848333069e11e4348806d1e1e342c3e282f7101a24dc27b827f11fd) (q (ReplayFast.packedGroup 6 0x94017838308ea002c22a85df053a01dc2f3834300fd00ee00e801b0002009c00481ef03ce007c012864b005e1a4437c81630015007601d801b003e057400e403b8b96002200ecaeb15de15b400e402f85820d64053833a8037006c00080270012007c017803b0c0a07bc01282c100b20ffc33385cb0d220fb443680770482002a01dc02f0012006c000801f05820164333860507da2b72017c00907361814000802703de079c012814f0a6e0f8c028843480171adc407867f08de002c25840278f8e0002012c1eb0f8d007e2e6800880373bf40004013959627745728abf0a5a2092004c001058200941db800900021f1c01286f7099a0b0477e844502060c2c333835d03e206ec1ac834f076e031c00185310c9613fc199898f03c63c0429f85e90ac616cc7e68ae4800b057467440018002010400183b7004e1a24303801b09f206d4046802f0dee17042e580130102026c02d800507be07b402580350076126c1dd86cd0252154c1f5400580b602040da86070d5e19dc002809107ae01ba009c00300820edc01385cb0b82006c0da802f027a000430382370b1a0e841f0839b07b6004c329827519aa02943108d991c4238540de8e12803701040da804100060edc01380010c0e01e402386f70b82007c040809b013e0f7c04486770cd2006a04fc00100821bdc00183b7004e170430380470d1201e400f80810136172c025803b0a66028400183b7004e1a2430380790b82172c37b8047003e020404d804b007614cc36680b5027a08dc1b4830504ba2c84177862107d6029458f809f015a2ae413a840e813f388c6da8e711bfa059c08c40898102181c34483df013e02ac054866f06c614cc079401f8b961704471858d0736004c5788ab915a6022456385f5003d02d61db8003004e17042e5860700f21a2437b83e907ba020404d855f00771bdc40b80a30ce600ec18340798a6213fc03c401b803623a2058c65d084102ae040860707fa099a054c6071259029e66a88df0671024630383810b0e0242052c15d08e6184c22340878d1219d43378571010d02861fe806f86c201ba04fc0810c0e0c3204dc4cd04f50246053892c810f1abc165815300690206303857303ca0f7a03cc39d173a0f340a68919050501be267845a80b71abc0764001808206d400180010852172c000805b019e11cc2fb800308520104046829100de01e403fc69119b213a433f8513105a184c0438dd518fa12e4231853f069e0a64285406f8a1a0c5c04c405b808214cc001800108521a2430281050522033c23985f70d2219fc037805b0c52144c66c882d09d211e42e08b51028a111a037c0410a66000c00084290d1218140828291019e11cc2fb806f015a18a4477406f8dee027a00fc15d0121000602081b5000100765698ab9003a2bba000c0a5008201bc04d813d04ea29bc050801f016200044f180951571007e299860509f211e40d6839b00fe2d440558547003e2b9a037c0a1014a0104078806f0b9614244b48ad30102278a037c04101421bdc037835d073a2e9c27f81f110b201241998d4d07d501be1ce8ba710b2260c03740a5876e0102050c04100060edc572405b89e6016a020c0d7008101e62e084468083010456e405180a202aa038ceed108d01062e68024807704f40e4888b0142184403c402580062b52005c46d0bee17ac53540038016009400188bc8017002c0da804100e2002c01d82c1014a3bf43e381e903c603fc01685890cc502960208071001600ec160857b0a361ab41608d070792125410884f300921f1c2278045014a0c1c78f84248083002c0da8071001600ec16080c71dfa0034103864b008101c6005803b00e2020e35782c10f8e1bdc266830b060e06d42c4835d0a622dfc1784081816e2b1a038c00b007600940018071036a00ec16080250af60026004851a80e30b0437b87c7099a3bf4222810306161a3c33381bb06ba07c41a781dd0d1a14c419988590db614fc1c385e90b0a1f547498aeb06f62bba029c12f0d5500363568082801700ec2bd87c7001600fc00b800c807f1bd42e284cc802f1abc77e82c10d1a0c1c00b803f0c06067c0d08f5b0e9900fe16086af060e0d74211830b0f8e012c77e80c703ea113c0e8803f0fc61004029819f0849014e160868d0382134426b83ea807f108c37a86011d52067c29d84310daa0f74052401785821abc18583070f8e012c77e80c70b1213d424a8793002e00fc37e80b300660382006c00b0b8a002c37a803b0f8e012c77e802500060ba4266800d160204ac46b850700ee055c1ac854b0a863c1c6d98e5b1cde0584075400d8f8e3bf4160857b001a17a403882a900a501c628d8f1f08f60a12006c6f50f8e133400682a90c06014e0f1804703723b54126826908462cec122400d8f8e077477e80c7058215ec0fa8d4901d2146c78f81d10c3211ec09382630151002e01d8efd001a04ac00180250312031c3e382c10d1a0b4c03884b70d5e002c06a80b50b2204441e080dd046e078c18e80ff0102095c36586c907ae1964025823300a63c2411f81c5086e0ed4192834d0f490376038803b05821a340068efd004a000c580857b001602d408886af023a1f1c063804508820c2c585835d200a2cc42f18453193603747b480e5015f03e406f80af038d03961e0891707d6122c1c38ac70306) (ReplayFast.packedGroup 6 0x17344b4895f0c0a000403584f9035a19c4333803080d70fb4020406792d2172c01485f712a2009400e40658052018629384910a8208f46ea882d0fae1af41e3832c80bf149c4ac402980522b6a02bc5cd005500562958014809f00043bb40458bd6176201bc52b0c9900a60da896713c21bdc45c8029006e04740278a830b8e2ba428283b702963bd454b85cd03ba19ac0228ae3158a15a41b688c514da02f425e8ab70afe14bc1d8404f805200dc169813d017e0c4454b402980522bc201bc03706222a0c02280571589011617486831df2171c568815915d2083c24684ed028e1a8c02781fd108e1b4c08e804505c60ac4257404f891a1ef43db85d70f821314263853f15b614141098e370b9a2adc2c980c915c5007e1a1801e808b01142e38ae90ad217345714045862a2bc201acd5f0652088a017c32d0fae1fdc3ea8e930be6184c63e805f1baa0d5431a4029800216e2013c4ff0a060182010ca7114b6077c548400b80d62582002c005003a00840138af1005e002c5e78001006a0fec2418028806b1a3435f82ef048a18341ba81dd17d20b0c57280f5006a2bba017c005003a002c02280050002009c578800b00a62b9453785fb0d022a6434e82bb15ba171457581750ad223443c1871f0e4615f42478387009e2b1a013c00b004e001400e8053005e01160c08aa8805f29bc1a58ae50be61a0400083f51531009e0028ae50be61a040008a99005e014c0138aa901b20fd2013c02f004200145728001003a1a3435f82c306ea2fa40f4802719062b72013ca990c7e0ffc19f82bd15de08541a78611004d00be010801d0d1a00bc55486bf0d4e2b72017caef00022a641a8801d0ab22b1c0028ae50d021a742b58c81105a123c0a44021800a2b94340800115321a7400e85e90d961b4436c8021066e18245788aef157218440178559158e0e24295804515520d44640832110590116304837503ba0fc442e402f80021b4436c801d0d96008419b8af115de18443048ab90bd2001457286811532014c2978b7115520b0c1ba8be904b203d2010c00515ca1a040008a99003a29bc0108af10c022ae4577800b00a614bc0178ccd155100be3008ab90a5e29bc1a58ae50d0200bc5f4402194de001457280011532007457786d10bd21a742b586110bb200fc3eb8aa90e1615fa002c01d000a17fc578804515de0cbc53785e90b82162c575837500422aa2002c01d065e1a340008add0dee172c2e08af115d61a643098a9914de14240338ac70d06149400286a700a60d2c03240058d7e2aa41a1800480cf14c427f8f0b131d01963418b35107e33a2010c34304320aec350856d0c1e040401080fa80c3000440889c480b70004408403780022a5a016c037005901660008954803b0004189801c80af23ac596405380a60c544f140538002274a017c11d005d014629f82128053000437a82a900520912024cc7d138e18d200fc56d0c2e17c410c82bb003d011e09e813b00aa0dd2022c001153101060008312807f1a741a883f68077275c53b811f12b500d610a83e6800b1a741a88004805f02542fe886480571aa477c85c701ee00aa016c0010b2d00a63ab8368804f1a740ff402583d604da00fc35101f5007654c85e51509006e1768b288033000401b40178bda1a0413e81db09660e1c0ee864101b5004e02b8dd4801b1bbc0b94009951e051c564400387c610b2000c0010006022c00880cd010a00647b484248007000c00080290012003437b81b50c3a13fc298818b12f1003644f8000801300040048883107a0c5c45e40098b9a000e00188a5000300342e080010582002435780130f8e19c4171805502e21afc0068591096e0f0411f801b03c60f5c119801d003e16243318016803f0ba409580651e120dac0e283b30f461e942d387911e6e251c235821703860bf4497821c802f0004004800d002619c435782c105c61f1c02a85c70036078c00e83c1000616246288ba309ce110c1a7853f002d0076016806680370f0416086af0f8e19c433782e300aa05c436686c90d1a03a40228441079e261c1ae860d1dfe171403080c51662178c64d891709be02bc76a4013801a002400080130ade01f43e340138026000400680090582031c3e3868d0b7e078c20280350b3e016a00bc00310523142009c001001a00241608efd00a60f042e380c70f8e1abc00186fd1626110428d8675123e0d3c0da860d12c22b942698f0e801b0004004800d00261f1c16086af004a1afc06086c91dfa12dc17484cd0092016c183821d0466172c117888b06d60eec11f8449075e3e9439940138002003400487c7018e079c043807c801b003400480010f8e00fc0418016801b002477c85d0801300242e0800d00060072006c0090b82000477e811d0012171c001801300020b040048efd001a081c06380030c962b52004c01b0012000c2e5801d836a2b5200dc00100121f1c1608efd0256042400d86a90d1e199c08e8b01003a007c01281e7005e009c0da81f907061adc40687b919b22a7c1a186f2804f1adc4058e93101a1ee408e83ef108e02c200fc00100121f1c77e811d00360b0409581090d1e2c04354801d0d6e20343dc8003108e2afa00ec1b500ed006e00080091dfa1f1c160812b02121aa4005c1b515b9002600485cb0076000400f801d0036009c004869103ce)))) (q (q (ReplayFast.packedGroup 6 0x3c005401584b23522002c00500b9003e0078311062a00140098a7a801f007400780138a0a001a007c001151d00361e8845c800f173c37880070b9a3bd4336866b002a06d4006851b1e020062006c5c70c421bc4639800d000e3bdc2e6814b03ba00a40968013002a2b2c19e8ef50cda0b8c0da801b0096184c3478667001e05cc3d88d53003e0d3c37380b9105e118c39083eb075a16642b68ae0803f1bc46398ef702b206d40a585c7041e3bd4333868706d20bac04981b704be12ec2aa83f280331bc4639800d000e171c77b820f0b9a052c0ee8029025a004c00a8acb009605643098ef50cda0b8c19e866b06da14c40a18f1f0b7a0f2c1bf853f1baa20c4386863505320da41808019028e01346cf401b8066007c31f4015800e052c0ee800d0de200a409685cd15a9004e003814b03ba00343788029025a173477b8a90800f004c77b8a710026254c00986f118e629e40148015001a15a400980070de23bd433581470c26006c53b848d09da00dc53d82a500a229d200dcf0100c229d200ac0130b9a29f2009c5cf0052004c77b85cd15221bc400680150c260e1c2f9832d0faa1f5c74987f7009100560108ef70de23bd400680130b9a1a14015801506920b640968a0f036a2f0a00ac00d0c261bc477a868f002a148c00d402b8be617d45d580c31785005600686130de23bd434786670cd63bdc1e6811518f217a400d8015036a1442010cef70de2003400985cd05a600840968a90803733a4289883e802b148c1e6809c801b00342e38ef71526004e188800a801b171c006802b029617340ee8013184a00546938c2c802b004c2e3800d0de2173c6178ef50d1e1f5c0228c2c802700ac0a581dd0de217342e78ef50cda0b8c77b85c7067a004c0da868f0cd6050c29880150bba0db4462838706fe07342de80b30a7e00a456f81870faa3a4c10786e9069e0da441182990b1e18dc766801b175a14bc508401b848e006c20a8bd48057171c53f40158de231cc77b85b68027171c56b400d801a1bc463985c71599003625080070b8e1234009814b0b9e17340ee802b18aa317c00686e1002a3032015c5c70056173456f402b8b8e001c0a581dd091a17cc0158ab3002b0e24367801480571bc42e3814b03ba3bd4250800d0056349c629402b8d1e1bc43eb804518a5003637885cd1dea19b433381b5001a146a009cef70b8e004c5008b4f10d6254a009c1b514f5001e3788ef50cda047417180070b8e29fc00980070de23bd4336811d05c6171c08381b500560c444df4013823a1bc477a866b032219b41718a7b023a1bc477a866b000e171c0c881411486047c4df4007806a001c3788c7315761bc42e685cf006a00ac77a866d023a0b8c3358c7303220f941e98523070e004c568802f186d004e5be8b79052e004a01ac0070de23bd4336811d05c600d40c4803b006a04743788ef50cd60f942918773032219b4171868f0b9e00a43098a7b155e1a141a485f509c100d601a80070de23bd408e866b13ae06444ed4035800e00ac3788ef50cda0474171866b028229dc188895a805b069c6b18368800f00d401681b50de23bd4336811d05c627442968121000d00be0368897113600ba01ac6f11dea19b408e82e314f600b6091800a80573bdc01a802b005a0494091893e805b00b477b8a8a806b00b40da8abd036a00ac77b8123132900b63788ef50cd6047477b8191151d00ae77b86f11dea19b408e82e314e1009e08580e7032e011a00fc5310aba125a00bc0010059002e02e85cf00ce01744b2800b12ae005c0038523095a1bc4343860b0236026200bc05d0de21a1c003852302de017a005c06712c215ac00b805d03ae257400089550d3a001c291868106a2002c4a8801f0052320441684910291007e2e18335006a0aa40ad8bcf1e0605a404b400b8002255402e806712c200fc00f800b1f09005e003852512b5002e2e18962800f001c4ac803d00ce2584013801c800f00ac4b48017007a254c003806712c21a0402c8951001617ec2b087030002255415982df023a08e45dc4059805625a437880171272001c03389610d0225942f6856b0962016401e895300ce258434085af03a6255c24786bf0526256a00bc00700ce258434089650bda005c4a8822712ae08642b0870516a6016200bc06712c225942b58007002d00f602e803d005200644af403d8b9e017200cc6f700ce25842e3850512c6052c0ee812c800f019c4b08019000e25640338961004f3be44ae85c712c6173c0324007800e256c013806b107a14dc1cc803d0606125c49c83450696255c1678950803300644b44007800e01764b4802b80ce00644b04007894201ac361806712c23be4378802b0b8e25744aa8963021e12342b4805d12ae0d0c1a282bb12a224e4643815503ba04340038eda80bb019c4b0806b05860dd40ee805d12c901ae4af895306922e0a033c06712be01ac4ab86bf0b9a25a40378953004a25441a58b8280df019c4af8349068e24e44a886f70a6a05aa035c06706860d044a8832f12a5019e03585cd12d2019c4ae895f0b9620f400080410b8204dc0f781e7034a192c275406b8b9a25a44af85cb0d1220f435f8041026e00945f483ef03ce162c1c182a10d4e18a4037406792be0a344ad85cd00ce01ac4ac852b00df25a44af85cb0052170403f896280d7) (ReplayFast.packedGroup 4 0xd3c00980071df200cc03a81b9002200c40ad85c7005a0da407e8503000614f44bc85cf07d20f741f182af04c2002c015802307e62a22001c005000e1bc41a7801106d200343ec83dd0005003600280070de20d3c00980330372171c018833d06d203f477c82e305ce0b1c7e185cf001a0abc1ee863b004900ce00286f1069e004c0198ef91df600c40ad85c7005a00ac1f98a8e8067001400383d5000a1bc41a7836901fa00cc2e782ae806700141a780110b8e00c419e8007063a00cc1ee863a80670014378834f06d23b6c171825f034231e2018c057000900be01583f2803f298c530801f14b500ae2a08ac8804b07a406540219df6023a00fc4ed00e207f200ec0d301a203341dc80628027004c002400d8796003200bc5cd000b001435980010082007403d801f004200a400b813703de079c02d80670c960c542e08a8d05162a4c30988188043172c00b401f802e016c0208001003a01ec10186f709f2007c29981ad0c0a028c018401f8082172c00081b5026e079c0f7801d00f6192c359867f08ea0e0c00f846f09621eec027806700a613c4121401f8082172c00e8383000206d409b81e703de01ec32584750d662fa408e804f00ce014c18a84f109ca02ea00ec041004a005a007c00f08ad006e47a800f8d1a003c343805c8033)) (q (ReplayFast.packedGroup 3 0x22007c00500063be40ac800b001a004433080130b8e2b5c2e78613005100360028ef9002600ac00280210b8e3be40ac800f06be1d84009854f1e2e00a400580070a060fa41f1836107f60a0400b811d033e00341328117003d003600280210052004c2e385cd001a2b5c0ee8014802f067403486311c86057c70b40158b2a2b52007c005000e140c2e386bf17d2005402385cd0d72003a00ac00517d2001c281802705860cfc00b800506ea2fa402a86f1002a068400d40218b9e0012008c00507d2001a001c00d000a004c77c86f1069e0da407e8003004200c40ad85c7005a00ba006c03100262a3a001c0050de2) (q (ReplayFast.packedGroup 1 0x4c37880071df20564005800d003a0da400881c3053e1f6400780091b36377c01c80e300e61c4c1ee83e30f563f5c72280431c8d0026002800b1df2) (ReplayFast.packedGroup 0 0x6400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33858 : (runProg 6 (evenMask 217) (s33858,get4 s33858 0) p33858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h45 h48 h63 h64 h76 h79 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z4947,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5735 u48 48),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z7044,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4127 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z5956,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7659,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R Z5204 u117 117),Z1386,Z1386⟩,⟨Z2280,Z6272,Z2280,Z2280⟩,Z3321⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4792 u48 48) u76 76),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5397 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u52 52),Z6706,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1047,(R Z4975 u117 117),Z1047,Z1047⟩,⟨Z1955,(R Z5771 u48 48),Z1955,Z1955⟩,⟨(R (R Z2872 u117 117) u127 127),Z7166,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4166 u20 20) u84 84),Z289,Z289⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5109 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨Z453,(R Z4608 u117 117),Z453,Z453⟩,⟨Z1450,(R Z5264 u117 117),Z1450,Z1450⟩,⟨(R (R u45 Z2321 45) u61 61),Z6420,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3375⟩,⟨⟨(R u80 Z691 80),(R (R Z4819 u48 48) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1754 100),Z5426,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 Z2644 116),Z6794,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,(R Z5036 u48 48),Z1081,Z1081⟩,⟨(R u7 Z1990 7),(R Z5803 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z7232,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z310 7),Z4211,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1265 121),(R (R Z5152 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z6104,Z2206,Z2206⟩,(R u62 Z3190 62)⟩,⟨⟨Z491,(R Z4740 u76 76),Z491,Z491⟩,⟨(R u62 Z1507 62),Z5305,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 (R u45 Z2413 45) 63),Z6500,(R u63 (R u45 Z2413 45) 63),(R u63 (R u45 Z2413 45) 63)⟩,Z3445⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4885 u48 48) u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1799 100),Z5479,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6889,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z5063 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2024,(R Z5857 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2951 121),Z7308,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4280,Z334,Z334⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2238,Z6192,Z2238,Z2238⟩,(R u63 Z3230 63)⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5366 u48 48),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u80 Z2495 80),Z6612,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3522⟩,⟨⟨(R Z887 u20 20),(R (R Z4918 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5568 u48 48) u117 117),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2741 u61 61),Z6909,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,Z4952,Z961,Z961⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7084,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4134 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z5976,Z2080,Z2080⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7850,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4539 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),Z5212,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u45 Z2296 45),Z6292,(R u45 Z2296 45),(R u45 Z2296 45)⟩,Z3328⟩,⟨⟨Z652,(R Z4796 u76 76),Z652,Z652⟩,⟨Z1729,(R Z5401 u48 48),Z1729,Z1729⟩,⟨(R u116 Z2598 116),Z6719,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1054,(R Z5005 u48 48),Z1054,Z1054⟩,⟨Z1963,Z5776,Z1963,Z1963⟩,⟨(R Z2876 u127 127),Z7175,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z293,(R (R Z4171 u20 20) u84 84),Z293,Z293⟩,⟨(R u96 Z1223 96),(R (R Z5113 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2161,Z6040,Z2161,Z2161⟩,(R u121 Z3048 121)⟩,⟨⟨Z462,(R Z4663 u48 48),Z462,Z462⟩,⟨Z1459,(R Z5270 u48 48),Z1459,Z1459⟩,⟨(R u62 (R u45 Z2358 45) 62),Z6436,(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R (R Z4855 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5457 u48 48),Z1758,Z1758⟩,⟨(R u116 Z2648 116),Z6857,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1093,(R Z5040 u48 48),Z1093,Z1093⟩,⟨(R u7 Z1996 7),(R Z5812 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2928,Z7261,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z316 7),(R Z4227 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5158 u20 20) u48 48) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z6124,Z2219,Z2219⟩,(R u126 Z3195 126)⟩,⟨⟨Z514,(R Z4746 u76 76),Z514,Z514⟩,⟨(R u62 Z1519 62),Z5313,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6516,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3456⟩,⟨⟨(R u1 Z830 1),(R (R Z4894 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1846 100),(R Z5491 u48 48),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2703 116),Z6894,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5068 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2053 u36 36),(R Z5864 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),Z7334,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5184 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z561,(R (R (R Z4766 u20 20) u76 76) u84 84),Z561,Z561⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5370,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u57 Z2509 57),Z6636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3533⟩,⟨⟨Z907,Z4923,Z907,Z907⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5577 u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2772,Z6919,Z2772,Z2772⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z4961,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,(R Z5748 u117 117),Z1936,Z1936⟩,⟨(R u63 Z2827 63),Z7092,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z261,(R (R Z4148 u20 20) u84 84),Z261,Z261⟩,⟨(R u71 Z1171 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5996,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),(R Z4563 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1397 28),Z5220,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u45 Z2306 45),Z6368,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R Z676 u16 16),(R Z4803 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u100 Z1740 100),Z5406,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z6726,Z2613,Z2613⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),(R Z5014 u48 48),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1974,(R Z5783 u117 117),Z1974,Z1974⟩,⟨Z2888,Z7204,Z2888,Z2888⟩⟩,⟨⟨Z297,(R (R (R Z4175 u20 20) u84 84) u117 117),Z297,Z297⟩,⟨Z1235,(R (R Z5142 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2186,Z6060,Z2186,Z2186⟩,(R Z3069 u127 127)⟩,⟨⟨Z483,Z4683,Z483,Z483⟩,⟨(R Z1471 u61 61),Z5283,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4863 u76 76),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1788 u36 36),Z5461,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2655,Z6875,Z2655,Z2655⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4036 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5048,Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5841 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7267,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z5162 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,(R u126 Z3201 126)⟩,⟨⟨Z519,(R (R (R Z4751 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨(R u63 Z1566 63),(R Z5323 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6576,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3500⟩,⟨⟨(R u65 Z847 65),(R (R Z4905 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5501,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6898,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4111,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5073 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,Z5890,Z2059,Z2059⟩,⟨(R u121 Z2959 121),Z7394,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4316,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1352,(R (R Z5190 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2258,Z6240,Z2258,Z2258⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u45 Z603 45),(R Z4775 u76 76),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u1 Z1668 1),(R Z5378 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z6660,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩,⟨⟨(R Z911 u84 84),(R Z4933 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u45 Z1879 45),(R Z5713 u117 117),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2781 62),Z6926,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z4970,Z1032,Z1032⟩,⟨Z1949,Z5758,Z1949,Z1949⟩,⟨(R u63 Z2839 63),Z7146,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z269,(R (R Z4154 u20 20) u84 84),Z269,Z269⟩,⟨Z1182,(R (R Z5100 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4580,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5233,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R (R u45 Z2316 45) u61 61),Z6400,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,Z3357⟩,⟨⟨(R u80 Z680 80),(R (R Z4809 u76 76) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1749 100),(R Z5412 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2634 u52 52),Z6747,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z5018,Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5797 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2905 116),Z7224,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4180 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R (R Z5146 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z6084,Z2194,Z2194⟩,(R u116 Z3105 116)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1495 u94 94),(R Z5296 u48 48),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2393 126),Z6476,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4869 u48 48) u76 76),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u100 Z1792 100),(R Z5469 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2659,Z6884,Z2659,Z2659⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4052 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R (R Z5057 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2019 71),(R (R Z5847 u48 48) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7282,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4260,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1299 28),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1580 96),Z5335,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u80 Z2487 80),Z6592,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3506⟩,⟨⟨(R u65 Z854 65),(R (R Z4912 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5542,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2731,Z6904,Z2731,Z2731⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5079 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z5918,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4380,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z5198,Z1379,Z1379⟩,⟨(R u100 Z2273 100),Z6252,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3317⟩,⟨⟨(R u45 Z615 45),(R Z4781 u76 76),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1692 65),Z5384,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6680,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3568⟩,⟨⟨Z915,Z4941,Z915,Z915⟩,⟨Z1898,(R Z5721 u117 117),Z1898,Z1898⟩,⟨(R u62 Z2789 62),Z6951,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R Z4948 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5736 u48 48),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z7047,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4128 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5085 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2073 100),Z5960,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7822,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4528 u48 48),Z387,Z387⟩,⟨Z1387,Z5205,Z1387,Z1387⟩,⟨(R u100 Z2282 100),Z6276,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3322⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4793 u76 76),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5398 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,Z6708,Z2585,Z2585⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z4976,Z1049,Z1049⟩,⟨Z1957,(R Z5772 u48 48),Z1957,Z1957⟩,⟨(R (R Z2873 u117 117) u127 127),Z7169,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4167 u20 20) u84 84),Z290,Z290⟩,⟨(R u96 Z1210 96),(R (R Z5110 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,(R u57 Z3034 57)⟩,⟨⟨Z456,Z4612,Z456,Z456⟩,⟨Z1453,Z5265,Z1453,Z1453⟩,⟨Z2348,Z6424,Z2348,Z2348⟩,Z3382⟩,⟨⟨(R Z703 u94 94),(R (R Z4822 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R Z5427 u117 117),Z1755,Z1755⟩,⟨(R u116 Z2645 116),Z6795,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5037 u48 48),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5804,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2917 116),Z7245,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z311 7),Z4216,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6108,Z2207,Z2207⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z492 u76 76),(R Z4741 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5307 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 (R u45 Z2415 45) 63),Z6504,(R u63 (R u45 Z2415 45) 63),(R u63 (R u45 Z2415 45) 63)⟩,Z3447⟩,⟨⟨(R u1 Z825 1),(R (R Z4886 u48 48) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1808,(R Z5488 u48 48),Z1808,Z1808⟩,⟨(R u116 Z2697 116),Z6890,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5064 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2952 121),Z7314,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4286 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5180 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2239,Z6200,Z2239,Z2239⟩,(R u63 Z3231 63)⟩,⟨⟨Z555,(R (R (R Z4763 u20 20) u76 76) u84 84),Z555,Z555⟩,⟨(R u96 Z1641 96),Z5367,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u80 Z2500 80),Z6620,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3524⟩,⟨⟨Z895,(R (R Z4919 u20 20) u84 84),Z895,Z895⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5570 u48 48),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2743 u61 61),Z6911,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z4955,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,(R Z5743 u117 117),Z1927,Z1927⟩,⟨(R Z2821 u117 117),Z7087,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4136 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z418 65),(R Z4540 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R Z5215 u48 48),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u45 Z2297 45),Z6352,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3333⟩,⟨⟨Z657,(R Z4797 u76 76),Z657,Z657⟩,⟨Z1732,Z5403,Z1732,Z1732⟩,⟨(R u116 Z2599 116),Z6720,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1060,(R Z5008 u117 117),Z1060,Z1060⟩,⟨Z1971,Z5777,Z1971,Z1971⟩,⟨(R (R Z2877 u117 117) u127 127),Z7176,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4172 u20 20) u84 84),Z294,Z294⟩,⟨Z1224,(R (R Z5138 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2162,Z6048,Z2162,Z2162⟩,(R u121 Z3058 121)⟩,⟨⟨Z472,(R Z4667 u48 48),Z472,Z472⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6440,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),(R Z4856 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z6858,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u48 48) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R Z5043 u117 117),Z1098,Z1098⟩,⟨(R u7 Z1997 7),(R Z5838 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),Z7262,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4228 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5159 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6128,Z2220,Z2220⟩,(R u126 Z3197 126)⟩,⟨⟨Z515,(R (R Z4747 u76 76) u117 117),Z515,Z515⟩,⟨(R u62 Z1520 62),(R Z5320 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6520,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3458⟩,⟨⟨(R u65 Z840 65),(R (R Z4899 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5492 u48 48),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6895,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2054 u48 48),Z5866,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2956 121),Z7337,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4299 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R (R Z5185 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u28 Z562 28),(R Z4768 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1659,(R Z5375 u48 48),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6644,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨Z908,Z4926,Z908,Z908⟩,⟨(R u100 Z1866 100),Z5578,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2774 62),Z6920,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R Z4962 u117 117),Z969,Z969⟩,⟨Z1937,(R Z5754 u48 48),Z1937,Z1937⟩,⟨(R u63 Z2830 63),Z7094,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z264,(R (R Z4150 u20 20) u84 84),Z264,Z264⟩,⟨(R u71 Z1172 71),(R (R Z5097 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6004,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),(R Z4564 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),(R Z5228 u48 48),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u45 Z2308 45),Z6376,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3352⟩,⟨⟨Z677,(R Z4804 u76 76),Z677,Z677⟩,⟨(R u100 Z1741 100),(R Z5408 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2629,Z6731,Z2629,Z2629⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),Z5015,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1975,(R Z5784 u117 117),Z1975,Z1975⟩,⟨(R (R Z2899 u52 52) u64 64),Z7212,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z298,(R (R (R Z4176 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨(R u57 Z1239 57),(R (R Z5143 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,Z3071⟩,⟨⟨Z484,Z4684,Z484,Z484⟩,⟨(R Z1472 u61 61),(R Z5292 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨(R u80 Z799 80),(R (R Z4864 u76 76) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1789 u36 36),Z5464,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,Z6878,Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5051 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R Z5843 u48 48) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z7274,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,(R (R Z5163 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2226,Z6152,Z2226,Z2226⟩,(R u126 Z3202 126)⟩,⟨⟨Z535,(R (R (R Z4752 u20 20) u76 76) u84 84),Z535,Z535⟩,⟨(R u63 Z1569 63),Z5330,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2482,Z6580,Z2482,Z2482⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R (R Z4906 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1851 100),(R Z5503 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2722,Z6900,Z2722,Z2722⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4112,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z5074 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2061 100),Z5898,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2960 121),Z7396,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,Z5193,Z1358,Z1358⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,(R u126 Z3304 126)⟩,⟨⟨(R u45 Z606 45),(R (R Z4777 u48 48) u76 76),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u1 Z1672 1),Z5379,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6664,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R Z912 u84 84),Z4934,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u45 Z1885 45),Z5714,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u62 Z2783 62),Z6927,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R Z4972 u48 48),Z1034,Z1034⟩,⟨Z1951,(R Z5768 u48 48),Z1951,Z1951⟩,⟨(R u63 Z2840 63),Z7147,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z270,(R (R Z4155 u20 20) u84 84),Z270,Z270⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5105 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z6016,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z436,(R Z4596 u48 48),Z436,Z436⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5261 u48 48),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R (R u45 Z2318 45) u61 61),Z6404,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,Z3359⟩,⟨⟨(R u80 Z682 80),(R Z4811 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1750 100),(R Z5413 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2635 u52 52),Z6755,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,Z5019,Z1078,Z1078⟩,⟨(R u7 Z1984 7),(R (R Z5798 u48 48) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2909 116),Z7226,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4182 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5148 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6086,Z2196,Z2196⟩,(R u116 Z3114 116)⟩,⟨⟨(R Z488 u76 76),(R Z4734 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5299 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3428⟩,⟨⟨Z811,(R Z4871 u76 76),Z811,Z811⟩,⟨(R u100 Z1793 100),Z5471,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2665,Z6885,Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,⟨Z1112,(R (R Z5058 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R (R Z5848 u48 48) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7287,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4273,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1300 28),(R (R (R Z5175 u20 20) u48 48) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2233,Z6180,Z2233,Z2233⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u96 Z1581 96),(R Z5336 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2488,Z6600,Z2488,Z2488⟩,Z3517⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4914 u20 20) u48 48) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5544 u48 48),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2735,Z6905,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨Z194,(R (R Z4123 u20 20) u84 84),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u20 20) u48 48) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2068 100),Z5926,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2964 121),Z7602,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4402,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z5201 u48 48),Z1381,Z1381⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,Z3318⟩,⟨⟨(R u45 Z618 45),(R Z4782 u76 76),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u65 Z1694 65),(R Z5386 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,Z3570⟩,⟨⟨(R Z916 u84 84),Z4942,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5722,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),Z6953,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z4949,Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5739 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z2815 126),Z7049,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4130 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5086 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2074 100),Z5964,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7836,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4530,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),Z5206,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2285 100),Z6280,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3323⟩,⟨⟨(R Z650 u109 109),(R Z4794 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1706,(R (R Z5399 u48 48) u117 117),Z1706,Z1706⟩,⟨(R Z2586 u52 52),Z6713,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,Z4977,Z1050,Z1050⟩,⟨Z1959,Z5774,Z1959,Z1959⟩,⟨(R Z2874 u117 117),Z7171,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z291,(R (R Z4168 u20 20) u84 84),Z291,Z291⟩,⟨(R u96 Z1217 96),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2157,Z6032,Z2157,Z2157⟩,(R u121 Z3046 121)⟩,⟨⟨Z459,(R Z4651 u48 48),Z459,Z459⟩,⟨Z1455,Z5266,Z1455,Z1455⟩,⟨(R u62 (R u45 Z2354 45) 62),Z6428,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R (R Z4852 u48 48) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨(R u116 Z2646 116),Z6818,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1084,(R (R Z5038 u48 48) u117 117),Z1084,Z1084⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2922 116),Z7257,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4220,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),(R (R Z5154 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,(R u62 Z3193 62)⟩,⟨⟨Z499,(R (R Z4744 u48 48) u76 76),Z499,Z499⟩,⟨(R u62 Z1510 62),(R Z5308 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 (R u45 Z2417 45) 63),Z6508,(R u63 (R u45 Z2417 45) 63),(R u63 (R u45 Z2417 45) 63)⟩,Z3451⟩,⟨⟨(R u1 Z827 1),(R (R Z4887 u48 48) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1817,(R Z5489 u48 48),Z1817,Z1817⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6892,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5066 u20 20) u48 48) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2046,Z5860,Z2046,Z2046⟩,⟨(R u121 Z2953 121),Z7320,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4287 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),(R (R Z5181 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,Z6208,Z2240,Z2240⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z556 28),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5368,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2501,Z6628,Z2501,Z2501⟩,Z3527⟩,⟨⟨Z897,Z4921,Z897,Z897⟩,⟨(R u100 Z1862 100),(R Z5573 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2744 u61 61),Z6912,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),Z4956,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5744,Z1928,Z1928⟩,⟨Z2825,Z7088,Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4146 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5093 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z421 65),Z4542,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),Z5217,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u45 Z2299 45),Z6356,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3335⟩,⟨⟨Z658,(R Z4799 u76 76),Z658,Z658⟩,⟨(R Z1734 u36 36),(R Z5404 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2602 116),Z6723,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5009,Z1070,Z1070⟩,⟨Z1972,(R Z5779 u117 117),Z1972,Z1972⟩,⟨Z2878,Z7185,Z2878,Z2878⟩⟩,⟨⟨Z295,(R (R (R Z4173 u20 20) u84 84) u117 117),Z295,Z295⟩,⟨(R u96 Z1228 96),(R (R Z5139 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2183,Z6052,Z2183,Z2183⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R Z4679 u117 117),Z473,Z473⟩,⟨(R Z1469 u61 61),(R Z5278 u48 48),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2367 62),Z6448,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3390⟩,⟨⟨(R u7 Z723 7),(R (R Z4861 u48 48) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨Z2651,Z6869,Z2651,Z2651⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1100,Z5044,Z1100,Z1100⟩,⟨(R u71 Z2007 71),(R (R Z5839 u48 48) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z7264,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5160 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,(R u126 Z3198 126)⟩,⟨⟨Z517,(R Z4748 u76 76),Z517,Z517⟩,⟨(R Z1521 u32 32),Z5321,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6524,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3495⟩,⟨⟨(R u65 Z843 65),(R Z4901 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1848 100),(R Z5495 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6896,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4107 u117 117),Z141,Z141⟩,⟨(R Z1128 u94 94),(R (R Z5070 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5869 u117 117),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z2957 121),Z7387,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1347 28),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,(R u126 Z3301 126)⟩,⟨⟨(R u28 Z566 28),(R Z4773 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z5376,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨Z909,Z4927,Z909,Z909⟩,⟨Z1871,(R Z5581 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6921,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨(R u63 Z2834 63),Z7106,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z267,(R (R Z4152 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z6008,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),(R Z4575 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1404 28),Z5230,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u45 Z2310 45),Z6380,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3353⟩,⟨⟨(R Z678 u16 16),(R (R Z4806 u48 48) u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1743,Z5409,Z1743,Z1743⟩,⟨Z2630,Z6739,Z2630,Z2630⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3903 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),Z5016,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1976,Z5786,Z1976,Z1976⟩,⟨(R (R Z2900 u52 52) u64 64),Z7218,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4178 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,(R u28 Z3081 28)⟩,⟨⟨Z485,(R Z4711 u117 117),Z485,Z485⟩,⟨Z1484,(R (R Z5294 u48 48) u117 117),Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4865 u76 76),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1790 u36 36),(R Z5466 u48 48),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2657,Z6880,Z2657,Z2657⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4040 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R Z5052 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2016 71),(R Z5844 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z7278,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4243,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1289 28),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2228,Z6160,Z2228,Z2228⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u63 Z1571 63),(R Z5333 u48 48),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u80 Z2484 80),Z6584,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R (R Z4907 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5537,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2723,Z6901,Z2723,Z2723⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4115,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R (R Z5077 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2062 100),Z5902,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2961 121),Z7569,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4344 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,Z5194,Z1359,Z1359⟩,⟨(R u100 Z2270 100),Z6245,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u45 Z609 45),(R Z4778 u76 76),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u1 Z1674 1),Z5380,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩,⟨⟨(R Z913 u84 84),Z4935,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u45 Z1888 45),Z5715,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u62 Z2786 62),Z6931,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z4973,Z1044,Z1044⟩,⟨Z1952,(R Z5769 u48 48),Z1952,Z1952⟩,⟨(R u63 Z2842 63),Z7158,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z287,(R (R (R Z4162 u20 20) u48 48) u84 84),Z287,Z287⟩,⟨(R Z1205 u20 20),(R (R Z5106 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),Z6020,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,Z4603,Z440,Z440⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨(R (R u45 Z2319 45) u61 61),Z6408,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,Z3372⟩,⟨⟨Z683,(R Z4816 u76 76),Z683,Z683⟩,⟨(R u100 Z1752 100),Z5420,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2642 116),Z6760,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5025 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5799 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),Z7227,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4184 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z489 u76 76),(R Z4735 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1497 u94 94),Z5300,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2396 u109 109),Z6484,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3430⟩,⟨⟨(R u1 Z814 1),(R Z4873 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1796 100),(R Z5474 u48 48),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2693 116),Z6887,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5059 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5850 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z7289,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4274,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1302 28),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,(R u63 Z3228 63)⟩,⟨⟨Z548,(R (R (R Z4759 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R u96 Z1584 96),Z5337,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u80 Z2489 80),Z6604,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3519⟩,⟨⟨Z864,(R (R Z4915 u20 20) u84 84),Z864,Z864⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5547 u117 117),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2738,Z6906,Z2738,Z2738⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4124 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5082 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z5930,Z2070,Z2070⟩,⟨Z2965,Z7604,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4407 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨(R u100 Z2276 100),Z6264,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3319⟩,⟨⟨Z620,(R Z4785 u76 76),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5387,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z6692,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3581⟩,⟨⟨Z917,(R Z4945 u48 48),Z917,Z917⟩,⟨(R Z1919 u109 109),(R Z5733 u48 48),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2792 62),Z7033,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,Z4950,Z958,Z958⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z7083,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4132 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5088 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2075 100),Z5968,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7841,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4531,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),Z5208,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2291 u76 76),Z6284,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3326⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4795 u76 76) u117 117),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1712,(R Z5400 u48 48),Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6717,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z5002,Z1051,Z1051⟩,⟨Z1960,(R Z5775 u117 117),Z1960,Z1960⟩,⟨(R (R Z2875 u117 117) u127 127),Z7174,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4170 u20 20) u84 84),Z292,Z292⟩,⟨(R u96 Z1222 96),(R (R Z5112 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2159,Z6036,Z2159,Z2159⟩,(R u121 Z3047 121)⟩,⟨⟨Z461,(R (R Z4659 u48 48) u117 117),Z461,Z461⟩,⟨Z1458,Z5268,Z1458,Z1458⟩,⟨(R u62 (R u45 Z2356 45) 62),Z6432,(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z4853 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5455,Z1757,Z1757⟩,⟨(R u116 Z2647 116),Z6855,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4012 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5039 u48 48),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5811 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2923 116),Z7260,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4226 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R (R Z5155 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,Z6120,Z2213,Z2213⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z503,(R Z4745 u76 76),Z503,Z503⟩,⟨(R u62 Z1518 62),Z5310,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2432,Z6512,Z2432,Z2432⟩,Z3455⟩,⟨⟨(R u1 Z828 1),(R (R Z4890 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1845 100),(R (R Z5490 u48 48) u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6893,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5067 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5863 u117 117),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u121 Z2954 121),Z7329,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5369 u117 117),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2507,Z6632,Z2507,Z2507⟩,Z3531⟩,⟨⟨Z899,Z4922,Z899,Z899⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5574,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2745 u61 61),Z6913,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z4960,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5747 u117 117),Z1931,Z1931⟩,⟨Z2826,Z7090,Z2826,Z2826⟩⟩,⟨⟨Z259,(R (R Z4147 u20 20) u84 84),Z259,Z259⟩,⟨(R u71 Z1169 71),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5988,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,Z3018⟩,⟨⟨(R u65 Z422 65),Z4543,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5218 u117 117),Z1393,Z1393⟩,⟨(R u45 Z2304 45),Z6360,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3341⟩,⟨⟨(R Z675 u16 16),(R Z4802 u76 76),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1735 u36 36),Z5405,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2611,Z6725,Z2611,Z2611⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z5010,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1973,Z5780,Z1973,Z1973⟩,⟨Z2882,Z7203,Z2882,Z2882⟩⟩,⟨⟨Z296,(R (R (R Z4174 u20 20) u84 84) u117 117),Z296,Z296⟩,⟨(R Z1231 u84 84),(R (R (R Z5141 u20 20) u48 48) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2185,Z6056,Z2185,Z2185⟩,(R u121 Z3060 121)⟩,⟨⟨Z476,(R Z4680 u117 117),Z476,Z476⟩,⟨(R Z1470 u61 61),(R Z5281 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2368 62),Z6452,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3412⟩,⟨⟨(R u7 Z725 7),(R Z4862 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),(R Z5460 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z6873,Z2652,Z2652⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R Z5047 u117 117),Z1101,Z1101⟩,⟨(R u71 Z2010 71),(R Z5840 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),Z7266,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4236,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6144,Z2224,Z2224⟩,(R u126 Z3200 126)⟩,⟨⟨Z518,(R Z4749 u76 76),Z518,Z518⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u127 127),Z6532,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R (R Z4904 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1849 100),(R Z5499 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6897,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3741⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4108 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z5071 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2058,Z5878,Z2058,Z2058⟩,⟨(R u121 Z2958 121),Z7392,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4313,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,Z6232,Z2252,Z2252⟩,(R u126 Z3302 126)⟩,⟨⟨Z599,(R Z4774 u76 76),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5377,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6656,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩,⟨⟨Z910,Z4932,Z910,Z910⟩,⟨(R u45 Z1876 45),(R Z5710 u48 48),(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u62 Z2780 62),Z6925,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z4969,Z1027,Z1027⟩,⟨Z1948,(R Z5757 u117 117),Z1948,Z1948⟩,⟨(R u63 Z2836 63),Z7125,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z268,(R (R Z4153 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R Z5099 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),Z4579,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1410 28),(R Z5231 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u45 Z2313 45),Z6392,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3355⟩,⟨⟨(R u80 Z679 80),(R Z4808 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1746,Z5410,Z1746,Z1746⟩,⟨Z2632,Z6744,Z2632,Z2632⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3914,Z35,Z35⟩,⟨Z1076,(R Z5017 u117 117),Z1076,Z1076⟩,⟨Z1977,(R Z5796 u48 48),Z1977,Z1977⟩,⟨(R (R Z2904 u52 52) u64 64),Z7223,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4179 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R (R Z5145 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z486,(R Z4712 u117 117),Z486,Z486⟩,⟨Z1487,(R Z5295 u48 48),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4866 u76 76),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1791,Z5467,Z1791,Z1791⟩,⟨Z2658,Z6882,Z2658,Z2658⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4050 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5845 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z7280,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4256,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1291 28),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1574 u32 32),Z5334,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2485,Z6588,Z2485,Z2485⟩,Z3505⟩,⟨⟨(R u65 Z853 65),(R (R Z4911 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1853 100),(R Z5538 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2729,Z6903,Z2729,Z2729⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4121 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),(R (R Z5078 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,Z5906,Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z7598,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4356 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1378,Z5197,Z1378,Z1378⟩,⟨Z2271,Z6248,Z2271,Z2271⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u45 Z612 45),(R (R Z4780 u76 76) u117 117),(R u45 Z612 45),(R u45 Z612 45)⟩,⟨(R u65 Z1689 65),(R Z5383 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6676,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3566⟩,⟨⟨(R Z914 u84 84),Z4938,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,(R Z5718 u48 48),Z1894,Z1894⟩,⟨(R u62 Z2787 62),Z6947,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z4974,Z1046,Z1046⟩,⟨Z1954,(R (R Z5770 u48 48) u117 117),Z1954,Z1954⟩,⟨Z2857,Z7164,Z2857,Z2857⟩⟩,⟨⟨Z288,(R (R (R Z4164 u20 20) u48 48) u84 84),Z288,Z288⟩,⟨(R Z1206 u32 32),(R (R (R Z5108 u20 20) u48 48) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2131 u109 109),Z6028,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3032 57)⟩,⟨⟨Z452,(R Z4606 u117 117),Z452,Z452⟩,⟨Z1449,Z5263,Z1449,Z1449⟩,⟨(R (R u45 Z2320 45) u61 61),Z6416,(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,Z3373⟩,⟨⟨(R u80 Z689 80),(R Z4817 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1753 100),Z5422,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2643 116),Z6763,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1080,Z5027,Z1080,Z1080⟩,⟨(R u7 Z1987 7),(R Z5800 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z7229,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4200,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1254 57),(R (R Z5151 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2200,Z6100,Z2200,Z2200⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z490 u76 76),(R Z4736 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1498 u94 94),Z5301,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R u1 Z817 1),(R (R Z4884 u48 48) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1797 100),Z5476,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2694 116),Z6888,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5062 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z7291,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4276,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1313,(R (R Z5178 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2237,Z6188,Z2237,Z2237⟩,(R u63 Z3229 63)⟩,⟨⟨(R u28 Z549 28),(R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5338,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u80 Z2493 80),Z6608,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3521⟩,⟨⟨Z882,(R (R (R Z4917 u20 20) u84 84) u117 117),Z882,Z882⟩,⟨(R u100 Z1859 100),Z5548,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2740 u61 61),Z6908,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4126 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5083 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z5942,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7637,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4408 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨(R u100 Z2279 100),Z6268,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3320⟩,⟨⟨Z631,(R Z4788 u76 76),Z631,Z631⟩,⟨(R u65 Z1698 65),Z5388,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z6700,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3589⟩,⟨⟨(R Z938 u20 20),Z4946,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R (R Z5734 u48 48) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2809 126),Z7037,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33858 ok33858)
