import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s31299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959412) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1117019159478976564) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6493920521460625080328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1666396739890462770) (lf 1044939578295173158) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 614411) (lf 125353386082390) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1053965470590124090) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1071957875511640072) (lf 7449862223) (lf 7449862223)) (node (lf 17249018049) (lf 8781623064364780814404) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 119859653607488) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 128657894506602) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 855785093665898508) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 86322065875085) (lf 1116987273641639980) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 134705744887830) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 8191246163922941165590) (lf 131407143526599) (lf 131407143526599)) (lf 3391859))) (node (node (node (lf 1597575) (lf 112162668757003) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 8486403093894271664182) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477229061188665412) (lf 7453178234893030866952) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8121147479) (lf 7969903260431649685546) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 128657893941354) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1053954475876499520) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173905) (lf 1044953869933281288) (lf 15101173905) (lf 15101173905)) (lf 3326217)) (node (node (lf 10256777044238822162438) (lf 15033663574) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 125359359737956) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272225) (lf 7231871355800711905300) (lf 15101272225) (lf 15101272225)) (lf 3473729)) (node (node (lf 6375858207) (lf 900819985864507444) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 1103478676869480486) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117020816129425608) (lf 7453250305681208459296) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060401163))) (node (node (node (lf 2483200005) (lf 1026926274868150283) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1026940574022533174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270217) (lf 7231862342004387381256) (lf 14564270217) (lf 14564270217)) (node (lf 141303956300009) (lf 8781541988576371720240) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302667) (lf 94568469397548) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 112163608510536) (lf 7449600047) (lf 7449600047)) (node (lf 679957) (lf 1044916486805815308) (lf 679957) (lf 679957)) (lf 3227927)) (node (node (lf 10805747849) (lf 1026915279751774252) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 9150639028225121796196) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 8191246162823429537812) (lf 15772442787) (lf 15772442787)) (lf 3293515)) (node (node (lf 158333969637392) (lf 1035933474257109044) (lf 158333969637392) (lf 158333969637392)) (node (lf 6644359235) (lf 134705745100848) (lf 6644359235) (lf 6644359235)) (node (lf 1071986469458690250) (lf 7305658340891777351716) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 94561490010123))) (node (node (node (lf 188423) (lf 1117002668079775816) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 918844287629197370) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 7453250292487068925960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248936159) (lf 972888582535184458) (lf 17248936159) (lf 17248936159))) (node (node (lf 3288604689) (lf 15033663540) (lf 3288604689) (lf 3288604689)) (node (lf 532529) (lf 1117012567778066504) (lf 532529) (lf 532529)) (node (lf 66526426882121) (lf 7969732107153134878732) (lf 66526426882121) (lf 66526426882121)) (lf 3408169)) (node (node (lf 1269787) (lf 981890283426283564) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 1103503963624030216) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074085041038983332) (lf 7969741119849947774998) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408231)) (node (node (lf 1335331) (lf 15033090100) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 134705745428568) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927727) (lf 828755801064947750) (lf 7449927727) (lf 7449927727)) (lf 1116987274648551468)))) (node (node (node (node (lf 286731) (lf 100064618528822) (lf 286731) (lf 286731)) (node (lf 3020201989) (lf 8412553067204515938358) (lf 3020201989) (lf 3020201989)) (node (lf 127007083520195) (lf 7969660047360073564168) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007219) (lf 7969885243834116915238) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 136348502523990) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 918844288031850560) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 8191210127429340741640) (lf 1958095) (lf 1958095)) (node (lf 3227907) (lf 1044953874362466378) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 112163609083976) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 15034171478) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321435) (lf 127555697999884) (lf 15101321435) (lf 15101321435)) (lf 3522871)) (node (node (lf 86321998758028) (lf 1053962171115716652) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325111) (lf 134702523744288) (lf 12819325111) (lf 12819325111)) (node (lf 9076870068535266394278) (lf 7453250302382673575962) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481))) (node (node (node (lf 1335443) (lf 123157785665594) (lf 1335443) (lf 1335443)) (node (lf 3691307043) (lf 119860459126838) (lf 3691307043) (lf 3691307043)) (node (lf 128106595147973) (lf 6493974564656153624584) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986667575) (lf 972878686393663536) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980775231620) (lf 136354475368568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 123159933616192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 113263389507728) (lf 5903624713299868942348) (lf 113263389507728) (lf 113263389507728)) (lf 3260685)) (node (node (lf 100615985488019) (lf 125359359230052) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 1035953273251348580) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 7231916391796985692180) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 14966595743) (lf 1026920777309929524) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695649) (lf 1103500667102363686) (lf 141300197695649) (lf 141300197695649)) (node (lf 61030076604459) (lf 1044931881311010848) (lf 61030076604459) (lf 61030076604459)) (lf 94568470110252))) (node (node (node (lf 10000343173) (lf 112163608395787) (lf 10000343173) (lf 10000343173)) (node (lf 3288653833) (lf 1026943872557416502) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 1044925282630533128) (lf 1663051) (lf 1663051)) (node (lf 9445854497302812360920) (lf 1071984266475061296) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1433735) (lf 112161730035756) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1035940077903855688) (lf 16040468655) (lf 16040468655)) (node (lf 565269) (lf 1044917586317459468) (lf 565269) (lf 565269)) (lf 3162395)) (node (node (lf 14563844233) (lf 819749695953223724) (lf 14563844233) (lf 14563844233)) (node (lf 136352328261814) (lf 1103464381204840456) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1044953870738587668) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539287)) (node (node (lf 12953329823) (lf 109956934729780) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 134704671424600) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7969759141945038684196) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 864785690750451723))) (node (node (node (lf 1237127) (lf 125358016880740) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 8412616119798322495546) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 7305703361494888349704) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847487) (lf 1071975470918910040) (lf 16577847487) (lf 16577847487))) (node (node (lf 1187981) (lf 112162401124406) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 9150611991234194735176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 7305658327697637818380) (lf 15101272265) (lf 15101272265)) (lf 3195179)) (node (node (lf 120407194837147) (lf 9150449846254446313516) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 134705744805900) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 7231916392896497319958) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 3422871587) (lf 125358956118068) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411994831) (lf 7453277330577507614758) (lf 131407411994831) (lf 131407411994831)) (lf 109960223064116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778298373) (lf 1008911881861595190) (lf 6778298373) (lf 6778298373)) (node (lf 1035937878814244998) (lf 6124994647185017716744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859795) (lf 1071984265803972646) (lf 1859795) (lf 1859795))) (node (node (lf 9887652990688889487364) (lf 126458467762187) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 8412616123096857378880) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8191237149027105013768) (lf 14966972615) (lf 14966972615)) (lf 3449251)) (node (node (lf 1220629) (lf 1026930676673052744) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 136354072559702) (lf 1499191) (lf 1499191)) (node (lf 14967070927) (lf 1044953870201716748) (lf 14967070927) (lf 14967070927)) (lf 3473723)) (node (node (lf 2214846487) (lf 1053965469650599980) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 1103473179177041956) (lf 12819292319) (lf 12819292319)) (node (lf 9076870067985174806694) (lf 6125057710773940551712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785))) (node (node (node (lf 1089541) (lf 900825487650652224) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1053954475205410870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 7305631303900850290696) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 1044939578966261808) (lf 2023655) (lf 2023655))) (node (node (lf 253963) (lf 1053967664244621323) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 1117012567241195584) (lf 3288719399) (lf 3288719399)) (node (lf 712787) (lf 6493920523659648335884) (lf 712787) (lf 712787)) (lf 3211535)) (node (node (lf 12416376981) (lf 1053967667600113764) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322663) (lf 1117021365079048298) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504023779) (lf 972878684514615316) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 12819095703) (lf 900822184887795764) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119008) (lf 1103490771766001706) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1630361895557480490) (lf 7305766425083811184672) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 13691486219))) (node (node (node (lf 11074117765) (lf 123158725189704) (lf 11074117765) (lf 11074117765)) (node (lf 162730942431240) (lf 8634103147273783115830) (lf 162730942431240) (lf 162730942431240)) (node (lf 129206509478091) (lf 7010510420318724866056) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445854496202495295672) (lf 972885284000301124) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1695919) (lf 1035922482765021228) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1026930672914841672) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 6493947545257412608012) (lf 48934106488855) (lf 48934106488855)) (lf 3178785)) (node (node (lf 14564139169) (lf 8633895976193365557292) (lf 14564139169) (lf 14564139169)) (node (lf 1414164371814629402) (lf 1103473177297993736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 130307766132933) (lf 6493974572352735019030) (lf 130307766132933) (lf 130307766132933)) (lf 3318163)) (node (node (lf 15100813469) (lf 1053952271081603124) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 134705745215550) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 7305703376888051138596) (lf 15906676941) (lf 15906676941)) (lf 94567060389932))) (node (node (node (lf 4899086345) (lf 128656551526411) (lf 4899086345) (lf 4899086345)) (node (lf 129205167022243) (lf 1053954475473846330) (lf 129205167022243) (lf 129205167022243)) (node (lf 15906480269) (lf 1044931879700398088) (lf 15906480269) (lf 15906480269)) (node (lf 140753999085758) (lf 8191237178713918963774) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1319057) (lf 1026920781068402742) (lf 1319057) (lf 1319057)) (node (lf 105564995944592) (lf 15034056790) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (lf 3326251)) (node (node (lf 120409073901723) (lf 1008916279237083180) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 1103478675661520916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608643271) (lf 1044931880639922198) (lf 128108608643271) (lf 128108608643271)) (lf 3309935)) (node (node (lf 12013838499) (lf 125359358771252) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 828739306377019400) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 855785095410728998) (lf 16040911023) (lf 16040911023)) (lf 9328836660)))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 900819986804178998) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 7305586267904576503816) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 891813892698193962) (lf 2040053) (lf 2040053))) (node (node (lf 95118293049477) (lf 136354072715384) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 119860459208768) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101190349) (lf 8191246156226359771144) (lf 15101190349) (lf 15101190349)) (lf 3178761)) (node (node (lf 85771907383428) (lf 15034056860) (lf 85771907383428) (lf 85771907383428)) (node (lf 65424633159703) (lf 136354475212886) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025179297) (lf 6493992585651732906004) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1103500666968145956) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835899593) (lf 828753601639006240) (lf 136904835899593) (lf 136904835899593)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 105562176667712) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 1035927976699150390) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1044923083607244808) (lf 13490495625) (lf 13490495625)) (node (lf 206716307161176) (lf 8781532981377116962864) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1117015865776078912) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 14563942551) (lf 864785690750517292) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1053968771675144294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 7969876226739257507860) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 1297071879269629968) (lf 105558888153140) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4765294659) (lf 134702523875376) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962059) (lf 1044943975939096608) (lf 131407411962059) (lf 131407411962059)) (lf 15033663627))) (node (node (node (lf 13221798021) (lf 1035937872303685639) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7379562422871689527354) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 7969741112153366380552) (lf 129207314768067) (lf 129207314768067)) (node (lf 17181868268) (lf 909835988728627270) (lf 17181868268) (lf 17181868268))) (node (node (lf 2214731789) (lf 105563585773620) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 123159933681736) (lf 4362477615) (lf 4362477615)) (node (lf 103367511405016791359471638) (lf 7453205258689818394636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211559)) (node (node (lf 972878685320429716) (lf 8412553061706957799468) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911276715) (lf 1103489669972656136) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041039229124) (lf 6494001593950499291158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424613)) (node (node (lf 15100813457) (lf 126457528238132) (lf 15100813457) (lf 15100813457)) (node (lf 4899512387) (lf 1103500669249847366) (lf 4899512387) (lf 4899512387)) (node (lf 1957999) (lf 972878685588357156) (lf 1957999) (lf 1957999)) (lf 123156846174252))) (node (node (node (lf 1138699) (lf 14630871126) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1026940574290968634) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (node (lf 2105593) (lf 8781623061066245931070) (lf 2105593) (lf 2105593))) (node (node (lf 1812111379) (lf 123157785837626) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 128657491853418) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 7453277316283856453644) (lf 122060489244874) (lf 122060489244874)) (lf 3457325)) (node (node (lf 8043618172539944263818) (lf 1053954474534322220) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 134705744871444) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 972878684648833046) (lf 131407277777063) (lf 131407277777063)) (lf 3457393)) (node (node (lf 15235080355) (lf 1035953265466703924) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 7969624018563054534664) (lf 47833655337027) (lf 47833655337027)) (node (lf 3014704) (lf 972878685722574886) (lf 3014704) (lf 3014704)) (lf 126452897726516))))) (node (node (node (node (node (lf 155653) (lf 864791193073483830) (lf 155653) (lf 155653)) (node (lf 3557072931) (lf 1117021358502264884) (lf 3557072931) (lf 3557072931)) (node (lf 98531217821732469624815622) (lf 828743704423596040) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023669) (lf 7305793449980110340134) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 126452897726550) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1117015865373425722) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 7231979435594699227144) (lf 1695947) (lf 1695947)) (node (lf 17248821441) (lf 1044946177512521798) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 123158188490816) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 136354475901048) (lf 12550824083) (lf 12550824083)) (node (lf 1576312102153994270) (lf 882806691430170636) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473717)) (node (node (lf 88521223348365) (lf 123159933452332) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 134705744920602) (lf 12953575583) (lf 12953575583)) (node (lf 135805726941383) (lf 1044953870872805398) (lf 135805726941383) (lf 135805726941383)) (lf 3424627))) (node (node (node (lf 1204363) (lf 112162669420602) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 8633977046484216512566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477229061188665352) (lf 6051252706886319079432) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 8121147447) (lf 1044953872214982698) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 128657893703691) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 119859653034048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101141137) (lf 1044957168468213768) (lf 15101141137) (lf 15101141137)) (lf 3178765)) (node (node (lf 10256777044239291965446) (lf 15034171548) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 126458871365734) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821409) (lf 7305658332095684329492) (lf 17248821409) (lf 17248821409)) (lf 3522881)) (node (node (lf 10805829787) (lf 100061329932340) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 134702523793446) (lf 141300197744801) (lf 141300197744801)) (node (lf 136355080093896) (lf 828759099197227040) (lf 136355080093896) (lf 136355080093896)) (lf 126452897726475))) (node (node (node (lf 4630683653) (lf 1035933476472012864) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1035947773277290550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 7305649318299359805448) (lf 15638012041) (lf 15638012041)) (node (lf 141303956185305) (lf 7969903263730184568880) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1433739) (lf 819749700650844204) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 119860459274312) (lf 11879702699) (lf 11879702699)) (node (lf 729157) (lf 8781316788803793485836) (lf 729157) (lf 729157)) (lf 3277079)) (node (node (lf 12416458901) (lf 1035922479140732972) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 9150639029324633423974) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1044943975133790228) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 10805829789) (lf 1053947873035026484) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 1103512762401538096) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690218) (lf 7453232293481722200100) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 819749699241558060))) (node (node (node (lf 319495) (lf 13691314262) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 900822185827434554) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980293) (lf 828759097586614280) (lf 13758980293) (lf 13758980293)) (node (lf 17248936127) (lf 127556906319946) (lf 17248936127) (lf 17248936127))) (node (node (lf 9731940489) (lf 125354795368500) (lf 9731940489) (lf 9731940489)) (node (lf 4362477585) (lf 1026943873765376072) (lf 4362477585) (lf 4362477585)) (node (lf 8120901705) (lf 1044925282898968588) (lf 8120901705) (lf 8120901705)) (lf 3457321)) (node (node (lf 1270031589404983306) (lf 1008911881190506540) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 104466155454618) (lf 134705744773128) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 8191102048734865047574) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 2617548835) (lf 125351037157428) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 134705745477726) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076833839) (lf 828759099599880230) (lf 61030076833839) (lf 61030076833839)) (lf 1116987274916986924)))) (node (node (node (node (lf 548875) (lf 100061329932299) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 8633913996089433210934) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 8191020976244990836744) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023651) (lf 1044943976341749798) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 15034171531) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 900825484362317888) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (node (lf 3260675) (lf 1071984269159415896) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 109961632464968) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 125358956118102) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195679) (lf 1071957875780075532) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 87971467526284) (lf 1117012565899018284) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819325103) (lf 1103489671583268896) (lf 12819325103) (lf 12819325103)) (node (lf 8781695141208057757862) (lf 7969786158045244817434) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408249))) (node (node (node (lf 1597587) (lf 1026922976333217803) (lf 1597587) (lf 1597587)) (node (lf 6912532515) (lf 123158994010166) (lf 6912532515) (lf 6912532515)) (node (lf 110514274869385) (lf 828750301493461000) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040055) (lf 999900284157935664) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 1035953267681312868) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 1026940574693621824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123159128408208) (lf 6051198665889813790732) (lf 123159128408208) (lf 123159128408208)) (lf 3293453)) (node (node (lf 819742003734659206) (lf 126458870857830) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1053967671760863332) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 7305703368091958116372) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 10671579287) (lf 1053942375476805684) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 134705745018918) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630363545429098570) (lf 882806692772347936) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100066028216374))) (node (node (node (lf 11074084997) (lf 109960223178824) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 1035951071812173878) (lf 3288637449) (lf 3288637449)) (node (lf 1486230763019452426) (lf 6272640657369000624136) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9445854497302812360888) (lf 972881985465417790) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695879) (lf 119858311430188) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1117004871196672072) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 6051225687487578062860) (lf 48934106587207) (lf 48934106587207)) (lf 3195163)) (node (node (lf 14564139157) (lf 981884785868062764) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 1103466580228128776) (lf 1531963) (lf 1531963)) (node (lf 195719848296484) (lf 8781623037976501747732) (lf 195719848296484) (lf 195719848296484)) (lf 3277145)) (node (node (lf 15100813471) (lf 119860189790260) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 134705074077790) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 1044928583044513828) (lf 15906726117) (lf 15906726117)) (lf 864785695783780396))) (node (node (node (lf 1368199) (lf 125358016593931) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 9150485882748046737466) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 7453277314084833198088) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577716415) (lf 127558248497246) (lf 16577716415) (lf 16577716415))) (node (node (lf 11879456905) (lf 100066027814966) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 9150620998433449492552) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711950553) (lf 7453232280287582666764) (lf 16711950553) (lf 16711950553)) (lf 3244331)) (node (node (lf 102814874558611) (lf 918844286689673260) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1103464382010146836) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 7305703369191469744150) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 6644097059) (lf 126458467762228) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 6124949611188743929864) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943823) (lf 7969786164642314584102) (lf 16040943823) (lf 16040943823)) (lf 13691314228)))) (node (node (node (node (lf 1106053) (lf 1053942377423388726) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8412580088802280210486) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278150) (lf 6493929528659879837704) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859763) (lf 7305703380186586021930) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 128657491050507) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 8486403099391829803072) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 1044942874816839688) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 1243022085866012676) (lf 1053952274437324872) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638307680279) (lf 125359358771286) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967070879) (lf 7231799298206673846292) (lf 14967070879) (lf 14967070879)) (lf 3522875)) (node (node (lf 4228128799) (lf 1117015864433901612) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 1103478676735262756) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835916005) (lf 6493992592248802672672) (lf 136904835916005) (lf 136904835916005)) (lf 3539321))) (node (node (node (lf 872488965) (lf 900825483422728203) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 119858981945398) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595147913) (lf 7453205256490795139080) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023607) (lf 7305793455477668479024) (lf 2023607) (lf 2023607))) (node (node (lf 647215) (lf 1117018060974129252) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1026943873228505152) (lf 4228259887) (lf 4228259887)) (node (lf 680003) (lf 828743704692031500) (lf 680003) (lf 680003)) (lf 3244303)) (node (node (lf 14563860629) (lf 1117019161895043174) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322647) (lf 1035953273654001764) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772459235) (lf 7969849205141493235732) (lf 15772459235) (lf 15772459235)) (lf 3293511)) (node (node (lf 14966579351) (lf 123157785034804) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231053472) (lf 1103503965905731626) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407546245323) (lf 7969849211738563002400) (lf 131407546245323) (lf 131407546245323)) (lf 10470088790))) (node (node (node (lf 13221601413) (lf 123158725222472) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8634112154473037873206) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 7231871349203642138632) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105589) (lf 999906881764573252) (lf 2105589) (lf 2105589))) (node (node (lf 7600842271574581133446) (lf 1053936881274535980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1035937872303800392) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 7453178237092054122508) (lf 47834326425623) (lf 47834326425623)) (lf 3211553)) (node (node (lf 14564139145) (lf 7379535393577343860780) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814563866) (lf 1103478674856214536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 130307766132901) (lf 7305631311597431685142) (lf 130307766132901) (lf 130307766132901)) (lf 3342687)) (node (node (lf 106113677893777) (lf 13690912820) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 1103490773510832196) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 7453277329477995986980) (lf 15906676909) (lf 15906676909)) (lf 119858311258156))) (node (node (node (lf 9740205138888510980100) (lf 136353133158520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 119859250380858) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 8781442887394336833544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753998954686) (lf 8781532989073698357310) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1450129) (lf 1053942378832674870) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 15034171596) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 7969759128750899150860) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 120409073868947) (lf 9150485875051465343020) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 1103489670777962516) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608643239) (lf 8781442895090918227990) (lf 128108608643239) (lf 128108608643239)) (lf 3375473)) (node (node (lf 15235063971) (lf 126458870415412) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 7231754255613330292744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1076488969238724782) (lf 882806693175001126) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 14630158347)))) (node (node (node (node (lf 1597573) (lf 900822189115768890) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 981894682143948854) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 7969669054559328321544) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 127555698245674) (lf 2007269) (lf 2007269))) (node (node (lf 112710479093893) (lf 125359359058020) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 123158994092096) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190345) (lf 1044943974328483848) (lf 15101190345) (lf 15101190345)) (lf 3211529)) (node (node (lf 1237015) (lf 125358017052772) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 1035953265466703958) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821471) (lf 8191093040436098662420) (lf 17248821471) (lf 17248821471)) (lf 3375425)) (node (node (lf 6375596059) (lf 8634112148975479734316) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 1103503965503078436) (lf 175926223028256) (lf 175926223028256)) (node (lf 1117020816129425608) (lf 7231871362397781671968) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 105558888153099) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1053942375477067830) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906181) (lf 6272631650169745866760) (lf 128107668906181) (lf 128107668906181)) (node (lf 25233924214) (lf 7453376415266868084784) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 1117019159478976523) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 8634103152771341254720) (lf 7449468971) (lf 7449468971)) (node (lf 119860928987282) (lf 7453151215494289850380) (lf 119860928987282) (lf 119860928987282)) (lf 3195157)) (node (node (lf 12416376969) (lf 94563771777068) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1117019166458445926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 8191237155624174780436) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 158331889238032) (lf 119859652853812) (lf 158331889238032) (lf 158331889238032)) (node (lf 5033730115) (lf 1103489672657010736) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 1044953871543894048) (lf 131407411962027) (lf 131407411962027)) (lf 128653330300939))) (node (node (node (lf 7231862348606289805445) (lf 1035937874518523976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 918839889582620730) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 1044926382142177288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249001711) (lf 972886383511928902) (lf 17249001711) (lf 17249001711))) (node (node (lf 3288473613) (lf 109961632350260) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 1026940575230492744) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 6272631652368769122316) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 972878684649324680) (lf 8633913990591875072044) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276699) (lf 1103490769484300296) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 828753600967917590) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457381)) (node (node (lf 15101075617) (lf 128656551526452) (lf 15101075617) (lf 15101075617)) (node (lf 6778560579) (lf 134705745281094) (lf 6778560579) (lf 6778560579)) (node (lf 7449960551) (lf 127555698196516) (lf 7449960551) (lf 7449960551)) (lf 1026915279751708683))) (node (node (node (lf 106507) (lf 15033491542) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 1117012566838542394) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 972878683709308936) (lf 7449731147) (lf 7449731147)) (node (lf 2105569) (lf 1044943978355015748) (lf 2105569) (lf 2105569))) (node (node (lf 1812127763) (lf 900825489059938368) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 136354073247864) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 7969786150348663422988) (lf 122060489244826) (lf 122060489244826)) (lf 3522861)) (node (node (lf 8043618172539877081226) (lf 119858310856748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 1103473178237517846) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805324288199) (lf 127555698081814) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)) (node (node (lf 12013887651) (lf 1053967664244621364) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 8190984947447971807240) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 999900283486847014) (lf 974947) (lf 974947)) (lf 128651921014836))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 981886985562439734) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 7231790284410349322248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 7969876236634862157862) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 126450683002891) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 7305766411889671651336) (lf 1695943) (lf 1695943)) (node (lf 3162371) (lf 1044953874094030918) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1026926278626541632) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 1117018065604640868) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1576312102153994270) (lf 891813890684928012) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522869)) (node (node (lf 87971467575444) (lf 1026940573351444524) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309487) (lf 1103472079396962336) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 1044957169407737878) (lf 131407143297191) (lf 131407143297191)) (lf 3539315))) (node (node (node (lf 1335435) (lf 102260353220619) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 9150485880549023481910) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 6125039683181291503624) (lf 13490512069) (lf 13490512069)) (node (lf 7986798679) (lf 882806693846089776) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046280383705464964) (lf 128657893974122) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 123158187917376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123159128408264) (lf 5534689831825006821388) (lf 123159128408264) (lf 123159128408264)) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 125358956576868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 128657894621290) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564909216) (lf 8191102047635353419796) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3547567)) (node (node (lf 10805829783) (lf 119858981683252) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 1103489671985922086) (lf 106115288670369) (lf 106115288670369)) (node (lf 136355080077512) (lf 7231916398394055458848) (lf 136355080077512) (lf 136355080077512)) (lf 94568470077484))) (node (node (node (lf 4630814725) (lf 1116998269764829248) (lf 4630814725) (lf 4630814725)) (node (lf 3288653861) (lf 1053962171786805302) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906121) (lf 7453223270889304653832) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956185273) (lf 8191327243009885143088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695883) (lf 864785696924631084) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 123158994157640) (lf 11879702695) (lf 11879702695)) (node (lf 729109) (lf 6124994649384040972300) (lf 729109) (lf 729109)) (lf 3293463)) (node (node (lf 14563942549) (lf 1116987273641361452) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 1103458883646619656) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542276) (lf 8781541973183208931348) (lf 195719848542276) (lf 195719848542276)) (lf 3359063)) (node (node (lf 106113677910173) (lf 1116998268757737524) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 134703329247300) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458493610) (lf 7969741127546529169444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 819749693805658123))) (node (node (node (lf 581639) (lf 14631403531) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 981894682412384314) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480331) (lf 7010555456314998652936) (lf 15906480331) (lf 15906480331)) (node (lf 17248805055) (lf 999917876880851032) (lf 17248805055) (lf 17248805055))) (node (node (lf 10805715085) (lf 136349911810100) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 1053965471529648200) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248486510664) (lf 6272640659568023879692) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3522857)) (node (node (lf 10404224882845061103626) (lf 8412580083304722071596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155389082) (lf 1103463281961631756) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808365639) (lf 1044926383081701398) (lf 61029808365639) (lf 61029808365639)) (lf 3359083)) (node (node (lf 2885984291) (lf 128649974693940) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 134706148212846) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503516619794991923246) (lf 7231916401692590342182) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064618266676)))) (node (node (node (node (lf 286739) (lf 123157517230134) (lf 286739) (lf 286739)) (node (lf 3557072901) (lf 918839889314185270) (lf 3557072901) (lf 3557072901)) (node (lf 927851487757353094) (lf 1044916486537379848) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 8191327237512327004198) (lf 2023635) (lf 2023635))) (node (node (lf 9887652990688889487364) (lf 125358956118027) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510409228) (lf 981894682815037504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 7453367386077380771848) (lf 14966972619) (lf 14966972619)) (lf 3285391)) (node (node (lf 14161240211) (lf 119860190478408) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 126458467762262) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321423) (lf 8191210129628363997196) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 1302559) (lf 1026943871886327852) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1103490771094913056) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 127555698114586) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1053944574500093963) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 1026932877441138742) (lf 6912663591) (lf 6912663591)) (node (lf 14564270279) (lf 7010483398720960593928) (lf 14564270279) (lf 14564270279)) (node (lf 16712130791) (lf 127555698294832) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 1035953265466703883) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 1035947773948379200) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 6124985642184786214924) (lf 123159128375440) (lf 123159128375440)) (lf 3326221)) (node (node (lf 10805764245) (lf 128657894113386) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 1117018066544164964) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 1044931880505704468) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 12819095707) (lf 1116992771199516724) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 1103512761730449446) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1630363545429098538) (lf 891813892027105312) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100066028249142))) (node (node (node (lf 13221568645) (lf 109960491614280) (lf 13221568645) (lf 13221568645)) (node (lf 162730942447652) (lf 1053965470321688630) (lf 162730942447652) (lf 162730942447652)) (node (lf 12175328513094792527882) (lf 6494001586253917896712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445854497302812229816) (lf 127556101013566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 123156846313516) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 119860189904968) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 12416458889) (lf 1008906383632285740) (lf 12416458889) (lf 12416458889)) (node (lf 34638576050203) (lf 1103469878763061256) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 1044957169273520148) (lf 128108474425509) (lf 128108474425509)) (lf 3211615)) (node (node (lf 10805813393) (lf 123158724673588) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 16443572408) (lf 14161600707) (lf 14161600707)) (node (lf 15906726093) (lf 828759099465662500) (lf 15906726093) (lf 15906726093)) (lf 900814492534374444))) (node (node (node (lf 1630343) (lf 126457528508518) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 119860459159610) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906480325) (lf 7969786148149640167432) (lf 15906480325) (lf 15906480325)) (node (lf 16040845503) (lf 130857454469230) (lf 16040845503) (lf 16040845503))) (node (node (lf 1187977) (lf 119858982518838) (lf 1187977) (lf 1187977)) (node (lf 97318457409680) (lf 9150639012831959007304) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885001) (lf 8191102043237306908684) (lf 16711885001) (lf 16711885001)) (lf 3260715)) (node (node (lf 120407060603027) (lf 900814489246040108) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1103472078591655956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238163494748198) (lf 7969786155846221561878) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260783)) (node (node (lf 11208532131) (lf 128657491050548) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649893058) (lf 6272523563778688778248) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040943791) (lf 1044931881713664038) (lf 16040943791) (lf 16040943791)) (lf 13690634251)))) (node (node (node (node (lf 1138821) (lf 1053942377691824182) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 8633941017687197483062) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 828744803935240200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 7969786166841337839658) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 136354072682616) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 9150485886046581620800) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 7453376393276635529224) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 10537312403) (lf 1117002669220626504) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 126458870415446) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 1044917586854330388) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244351)) (node (node (lf 6375612447) (lf 8486529189186280128556) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1103489671851704356) (lf 1581121) (lf 1581121)) (node (lf 128108608659657) (lf 7305649331493499338784) (lf 128108608659657) (lf 128108608659657)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 112163072041024) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427555) (lf 123157516828726) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 7969714090555602108424) (lf 14564270277) (lf 14564270277)) (node (lf 16577781943) (lf 7969876242132420296752) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1035951072483262528) (lf 7449485359) (lf 7449485359)) (node (lf 679955) (lf 7010429357724455305228) (lf 679955) (lf 679955)) (lf 3260687)) (node (node (lf 10805764233) (lf 819749693805723692) (lf 10805764233) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 1053967672163516516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 8781505944386189901844) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 14966841503) (lf 900825483422728244) (lf 14966841503) (lf 14966841503)) (node (lf 1153027619828400288) (lf 134705745051690) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407546245291) (lf 1044942876427452448) (lf 131407546245291) (lf 131407546245291)) (lf 14631010315))) (node (node (node (lf 11074183301) (lf 1026930675263766600) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 9150620988537844842550) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 7305658325498614562824) (lf 129206375243971) (lf 129206375243971)) (node (lf 2105581) (lf 127556503666756) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 1116987276057837612) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1053952271081717832) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 828750301761896460) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 828750302433935496) (lf 981886984891351084) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414162721943142426) (lf 134702523547656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 1044923084546768918) (lf 128108474179749) (lf 128108474179749)) (lf 3375461)) (node (node (lf 123705863938193) (lf 14631403572) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 1103500669115629636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 7969786163542802956324) (lf 15906480301) (lf 15906480301)) (lf 119858310512651))) (node (node (node (lf 13490004101) (lf 136353133191288) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 123157785264186) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 855785093397463048) (lf 1695823) (lf 1695823)) (node (lf 140753462083774) (lf 1044943977952362558) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1204243) (lf 112162669559866) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 125358956970084) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1044928581433901068) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 119860459044908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1103490770289606676) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726957799) (lf 882806692101259286) (lf 135805726957799) (lf 135805726957799)) (lf 3408241)) (node (node (lf 11476983971) (lf 128657893703732) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 7305541231908302716936) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 3014766) (lf 891813892429758502) (lf 3014766) (lf 3014766)) (lf 15033491508)))) (node (node (node (node (lf 1204359) (lf 900822184887795723) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 1008916279908171830) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 8191029983444245594120) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7453367404769078444074) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 126458870685798) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 1026932878112227392) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101173961) (lf 7969903241739952013320) (lf 15101173961) (lf 15101173961)) (lf 3227913)) (node (node (lf 10256632915856606773254) (lf 128656551936106) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1117018059967332438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321377) (lf 6494001592850987663380) (lf 15101321377) (lf 15101321377)) (lf 3408193)) (node (node (lf 4228112407) (lf 9150620983040286703660) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 134705745002532) (lf 175926222913568) (lf 175926222913568)) (node (lf 136355080093924) (lf 7305658338692754096160) (lf 136355080093924) (lf 136355080093924)) (lf 10470088715))) (node (node (node (lf 2483134469) (lf 119859652853771) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1116992771199778870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 6493992579054663139336) (lf 128106595131529) (lf 128106595131529)) (node (lf 206716307161176) (lf 7969885249331675054128) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 1117019160754192486) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9150620994035402981440) (lf 4228243495) (lf 4228243495)) (node (lf 729171) (lf 7969660049559096819724) (lf 729171) (lf 729171)) (lf 3162391)) (node (node (lf 14563860617) (lf 119858310578220) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 1117021365481701482) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 1044942875622146068) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 158333969637406) (lf 123158187737140) (lf 158333969637406) (lf 158333969637406)) (node (lf 5033746499) (lf 1103490772168654896) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 6494001601647080685604) (lf 131407411765419) (lf 131407411765419)) (lf 136349911933048))) (node (node (node (lf 1105927) (lf 1053952273028038728) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 981890284365807674) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 6494019600652427411464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17249001695) (lf 999907981276201030) (lf 17249001695) (lf 17249001695))) (node (node (lf 2214731785) (lf 13691486260) (lf 2214731785) (lf 2214731785)) (node (lf 401453) (lf 1035947774485250120) (lf 401453) (lf 401453)) (node (lf 5973401673) (lf 6493992581253686394892) (lf 5973401673) (lf 5973401673)) (lf 3260711)) (node (node (lf 972878685320429704) (lf 918839888643096620) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911211163) (lf 1103492968507588616) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003056068993060733092) (lf 7231871356900223533078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539301)) (node (node (lf 123708011454609) (lf 136353133035572) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778593349) (lf 134705745313866) (lf 6778593349) (lf 6778593349)) (node (lf 7449960527) (lf 7969885242734605287460) (lf 7449960527) (lf 7449960527)) (lf 1035922481355735084))) (node (node (node (lf 221195) (lf 15033090059) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1026943872825851962) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 999900281473581064) (lf 6375989319) (lf 6375989319)) (node (lf 2105537) (lf 1044946177378304068) (lf 2105537) (lf 2105537))) (node (node (lf 10134659219) (lf 112163072213056) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 125359359623268) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 8191147079233580695564) (lf 122060489179290) (lf 122060489179290)) (lf 3375413)) (node (node (lf 88521223397525) (lf 123156845740076) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372703) (lf 1103478675795738646) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805324288167) (lf 7969876227838769135638) (lf 135805324288167) (lf 135805324288167)) (lf 3539313)) (node (node (lf 15235113123) (lf 1117018059967332404) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 5534689829625983565832) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 127555698212902) (lf 974899) (lf 974899)) (lf 128652189450292))))) (node (node (node (node (node (lf 155659) (lf 900819990092513334) (lf 155659) (lf 155659)) (node (lf 3557138469) (lf 1008908583326662710) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768159698950) (lf 7305577260705321746440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 8191237165519779430438) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 126453166162006) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 9150639005135377612858) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 7453340364479616499720) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 8781623065464292442182) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 1035933477881299008) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1117019165116268646) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025195727) (lf 972878683977744396) (lf 123710025195727) (lf 123710025195727)) (lf 3359031)) (node (node (lf 87971467575436) (lf 1035947772606201900) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309471) (lf 1103478676466827296) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394310) (lf 828753601236353050) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619))) (node (node (node (lf 1597579) (lf 119859250151435) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 112162400550966) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 6272613635771236352008) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 891813893100847152) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980976582794) (lf 136354475335800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1026926274868330560) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008919579920498832) (lf 5682263784414951669772) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3244301)) (node (node (lf 12282159251) (lf 136354072854648) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 136354476015736) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 7453250299084138692628) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 12819112095) (lf 123157516566580) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 1103490771497566246) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 7305703374689027883040) (lf 1925227) (lf 1925227)) (lf 94568469331979))) (node (node (node (lf 9463472261) (lf 112163608911944) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 1117012566570106934) (lf 2617548809) (lf 2617548809)) (node (lf 8560262138234951729288) (lf 7969732104954111623176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835801273) (lf 1044953872617635888) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 900814493943660588) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1026932878649098312) (lf 12819243183) (lf 12819243183)) (node (lf 5973254165) (lf 6493929530858903093260) (lf 5973254165) (lf 5973254165)) (lf 3326231)) (node (node (lf 12416360585) (lf 918834391084875820) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1103463281693196296) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542244) (lf 8781559987581718446100) (lf 195719848542244) (lf 195719848542244)) (lf 3424599)) (node (node (lf 123705863954589) (lf 112163608395828) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 134703463465030) (lf 14161584323) (lf 14161584323)) (node (lf 1062978719843958954) (lf 1044926384021225508) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 837764092583575563))) (node (node (node (lf 1122439) (lf 14631403659) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 1008916280176607290) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758980237) (lf 7231916385199915925512) (lf 13758980237) (lf 13758980237)) (node (lf 16577847519) (lf 127557845844056) (lf 16577847519) (lf 16577847519))) (node (node (lf 11879456909) (lf 900819991501799478) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1117015866312949832) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 828753600296828940) (lf 136904298930377) (lf 136904298930377)) (lf 3162411)) (node (node (lf 102815008792731) (lf 8633941012189639344172) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 1103500665357533196) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029808136231) (lf 828759098526138390) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 2886000675) (lf 15034171444) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 5460866824533992112136) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943847) (lf 7305703377987562766374) (lf 16040943847) (lf 16040943847)) (lf 105557411659787)))) (node (node (node (node (lf 548883) (lf 1026920779659116598) (lf 548883) (lf 548883)) (node (lf 6778429477) (lf 981890284097372214) (lf 6778429477) (lf 6778429477)) (node (lf 8486430125394151096454) (lf 6051207670890045292552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023603) (lf 1044953871946547238) (lf 2023603) (lf 2023603))) (node (node (lf 1206973497100812292) (lf 125358956437604) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292645) (lf 1008916280579260480) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7969876220142187741192) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 123158725361736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 128657491050582) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321375) (lf 7969903243938975268876) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 2214846491) (lf 1035951071141085228) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 134705744969760) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 7969849208440028119066) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1116994971229945914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1035940076695896118) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638012103) (lf 7231844327605877866504) (lf 15638012103) (lf 15638012103)) (node (lf 16712130743) (lf 1071957878195994672) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 1053967666190827620) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1053962172457893952) (lf 3288719403) (lf 3288719403)) (node (lf 123158994157712) (lf 6272559594774731063308) (lf 123158994157712) (lf 123158994157712)) (lf 3162383)) (node (node (lf 10134659209) (lf 136354475507832) (lf 10134659209) (lf 10134659209)) (node (lf 105015642742935) (lf 1117019166055792742) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024067) (lf 891813891221798932) (lf 6913024067) (lf 6913024067)) (lf 3227975)) (node (node (lf 14966579355) (lf 864793387331960884) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119024) (lf 1103489672254357546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1630363545428901930) (lf 127555698163744) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 105563585773579))) (node (node (node (lf 10000375941) (lf 119860190306376) (lf 10000375941) (lf 10000375941)) (node (lf 162730942447624) (lf 1117015865104990262) (lf 162730942447624) (lf 162730942447624)) (node (lf 120410416455883) (lf 828753600028393480) (lf 120410416455883) (lf 120410416455883)) (node (lf 9187586568371679461560) (lf 891820490707484740) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695903) (lf 1026915283510263852) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 123158724788296) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 6272586616372495335436) (lf 52232775720983) (lf 52232775720983)) (lf 3293467)) (node (node (lf 14563942537) (lf 8412535047308448284716) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814629418) (lf 1103472077786349576) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909316706469) (lf 6125039690877872898070) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 12953329821) (lf 1026930672914726964) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 134706147819630) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 7231916400593078714404) (lf 15906726061) (lf 15906726061)) (lf 112161729118219))) (node (node (node (lf 1122313) (lf 126457528238091) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 123158994042938) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758931085) (lf 8191147077034557440008) (lf 13758931085) (lf 13758931085)) (node (lf 140753999085790) (lf 7969876249829001691198) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 11879587985) (lf 123157517402166) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 14631403606) (lf 105564995960976) (lf 105564995960976)) (node (lf 136354476007624) (lf 828755799320117260) (lf 136354476007624) (lf 136354476007624)) (lf 3309867)) (node (node (lf 120409073885339) (lf 981894681472860204) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 1103473178103300116) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777123) (lf 8191147084731138834454) (lf 131407277777123) (lf 131407277777123)) (lf 3285391)) (node (node (lf 11476967587) (lf 136354072559668) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 6493884492663606050824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911055) (lf 8781442903887011250214) (lf 16040911055) (lf 16040911055)) (lf 9060401204)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 918844287360761910) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 7231799291609604079624) (lf 1646665) (lf 1646665)) (node (lf 1108019663920054450) (lf 1044931881982099498) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112711552868493) (lf 136354072559627) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 112163071639616) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214409) (lf 7969885227341442498568) (lf 13893214409) (lf 13893214409)) (lf 3383707)) (node (node (lf 10537312389) (lf 14631403676) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 128657893703766) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321433) (lf 7969687075554907602964) (lf 15101321433) (lf 15101321433)) (lf 3309887)) (node (node (lf 2080595991) (lf 8634103141776224976940) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1103490771363348516) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915977) (lf 6494001599448057430048) (lf 136904835915977) (lf 136904835915977)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 112163071459339) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1026920777310191670) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 8191075019440519381000) (lf 15638012101) (lf 15638012101)) (node (lf 2039929) (lf 8191237171017337569328) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 1053968763756265483) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1053965470992777280) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 12416458903) (lf 837764092583641132) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 1117018066946818148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 7305793440084505690132) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 1318945) (lf 112163071459380) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1103512761998884906) (lf 1597507) (lf 1597507)) (node (lf 130307900137643) (lf 8781532972581023940640) (lf 130307900137643) (lf 130307900137643)) (lf 14631010443))) (node (node (node (lf 13221666949) (lf 1026930675532202056) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 9150639002936354357302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314784459) (lf 7453232278088559411208) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007277) (lf 1071964475802632260) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 102265050841140) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1117002666804428872) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277089)) (node (node (lf 972865490509791368) (lf 1008908582655574060) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11584834533905444192282) (lf 1103486371437723656) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 130307497435301) (lf 6493992586751244533782) (lf 130307497435301) (lf 130307497435301)) (lf 3391845)) (node (node (lf 123708011454621) (lf 15034056756) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 134705745264708) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 1044931881579446308) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 123156846141484))) (node (node (node (lf 900799099506311300) (lf 14630838358) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695816810634) (lf 123159933567034) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (node (lf 135255903944894) (lf 1044953873557159998) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1543675923) (lf 119859250954298) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 126458468597862) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 828759097855049740) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 8043492070650799079562) (lf 123158993928236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1103503964429336596) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777095) (lf 891813891356016662) (lf 131407277777095) (lf 131407277777095)) (lf 3441009)) (node (node (lf 12013854883) (lf 136354475212852) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 7453115184498247565320) (lf 1630279) (lf 1630279)) (node (lf 24696963120) (lf 909828290939273254) (lf 24696963120) (lf 24696963120)) (lf 125351036878859)))) (node (node (node (node (lf 1335431) (lf 900822189384204346) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 8412616117599299239990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1044917586049024008) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 1044943976610185258) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 126458870415371) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1035940077366984768) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758963857) (lf 8191327221019652587528) (lf 13758963857) (lf 13758963857)) (lf 3260681)) (node (node (lf 10256777031044682629126) (lf 14631010390) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 1117019159478976598) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17248821465) (lf 828753600833699860) (lf 17248821465) (lf 17248821465)) (lf 3440961)) (node (node (lf 6375596055) (lf 9150638997438796218412) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1103512761596231716) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108541542600) (lf 1044926383752790048) (lf 128108541542600) (lf 128108541542600)) (lf 13691314187))) (node (node (node (lf 4630618117) (lf 123158188318784) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 123159933534262) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 828752500516749320) (lf 15638143177) (lf 15638143177)) (node (lf 25233924184) (lf 1044943977012838448) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695889) (lf 1117021359509012586) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 9150639008433912496192) (lf 7449468967) (lf 7449468967)) (node (lf 680005) (lf 8191020978444014092300) (lf 680005) (lf 680005)) (lf 3211543)) (node (node (lf 14564139159) (lf 123156845461548) (lf 14564139159) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 9150621013826612281444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 8781532965983954173972) (lf 15772442819) (lf 15772442819)) (lf 3260747)) (node (node (lf 1297071879269629968) (lf 1026926274868150324) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5570617411) (lf 1103500667773452336) (lf 5570617411) (lf 5570617411)) (node (lf 129207851638955) (lf 828753601907441700) (lf 129207851638955) (lf 129207851638955)) (lf 136349911965816))) (node (node (node (lf 73735) (lf 1117002667811340360) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 1008911882130030650) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478226456714) (lf 7305676339897124077576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17249001663) (lf 127556637884486) (lf 17249001663) (lf 17249001663))) (node (node (lf 3288473609) (lf 14631010356) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 1053962172994764872) (lf 4362477613) (lf 4362477613)) (node (lf 8120901719) (lf 7453223273088327909388) (lf 8120901719) (lf 8120901719)) (lf 3309863)) (node (node (lf 972878685320413320) (lf 864785692227010604) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 102816351084699) (lf 1103500665089097736) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074083391570215076) (lf 7305658333195195957270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079)) (node (node (lf 8265006124671624773776) (lf 14630436916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940559313576148996) (lf 1103503968992739416) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927759) (lf 1044953871812329508) (lf 7449927759) (lf 7449927759)) (lf 1053936877918584843))) (node (node (node (lf 352267) (lf 15033524310) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1035951072080609338) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 127555697967112) (lf 7449731143) (lf 7449731143)) (node (lf 17249018081) (lf 1044953873959813188) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 105563585953856) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 126458871251046) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 1044931879968833548) (lf 120410617757850) (lf 120410617757850)) (lf 3391797)) (node (node (lf 88521223397517) (lf 1026915279752052780) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 1103500666028621846) (lf 12953575607) (lf 12953575607)) (node (lf 128108608413863) (lf 1044942875756363798) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 1053968763756265524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 5903624711100845686792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059)) (lf 136348502523956))))))
set_option maxRecDepth 524288 in
private def p31299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e3bf860080231a2c00846898d120042343c68700211a16342801086db0d340cc82b906d93efe07d8f2180c23c827c6c4851f193d560358f549de7021c77944af810e12ba776c0871dd93bae30c8eea8ca31864328464f8c32193a756c06d1d593afe0788ebe88b7022422d40a9810602a2052c0830149156e30d855a847701ac11d445d81121172121c06b048508fe035823e847b01ac11e424180d6090213dc08704f509ce043827284eb021c13a4277810e09da753c0871d4d09e604382788c931864324440f80da103a095c0690255028e04180a28143020c05040a78106029a2acc61b0ab1158630d85608abb186c2ae455f8c36157a03bc06700ed192e30c864a8c9b18643264e99810a3a620bbc08502ed05d60428174882301b4208441380da104a76ac3cb1da93af60258ebc9e5303b47944fbd8cf619627ddc5d10cb13ee629f802e9f6f1c0c37cc77b0df13ed623885229f670ea432c85d1043d3ec63418e9e9ed7066403183171ed53b3628e8ecc882b01b420a47178ea21c5a36dc6db0f0e1c523a1c7190e851b263ca86c89f5f03dc08e4fad8552039c1774fab81e60d041774fa9810a06bc7cd4fa7841e3a927d2c02d07e53e8e0f682208dd31ba412e4ea9810e3aa27d0c067009601da35ac4910b2102d635a80b49f3f04ec19f4f9d81e612140694f9b81e63dee24380d28d830b2417746b380be02d402f86b30f0e1b047bd811c9f330e5c0dc4f9781d2062a7cac07f1e793e4e18b868c9f231cac34c4f8f8d961cb27c6c06b085e15fc2094f7d877a3df27c5c0f30e5d3e26396873b8f2e1cea397c0870586034a22fc08908bd1af605a86bd023d1abe05a86af0d661e543c386990e5e01cc00283fe88c302242304f8780d60b140694f85817e03441764091806602427c1c0bf05dd3cbe797808c9f03148425646b98d7202d27bfc0bb019a0bb27bec5a908993dee188823a9ef31abc05a47818f321e0430046ef8ea21bba394c7870e513dde0f782a68e6b1c6439a4f2f9e5e02d27bac051052a3dce0f7821a8d631ac405a4f7183da1b327b7c05f01ae02340398f6d8d3a1a9a7b5c0fb0239095e1a682569ebf03347af4f6980fe095a7b3c24d0dc61e4237fc7990dfd3d9616d839c9ec703bc1d28f588e1b1e643864f6180be03740c881b9023a3c5436a4f5f81760bba7aec2f71e1d3d6e07782ee881b01b424283c308191aae37787510d553d6616282ee9eaf1e3438f4f55858a08ea7a9c7030dc71dec371471b885e12a2385c70b0f361c6c7a8c2e107311e363c7878c8d6f1adc05a4f4f86820ec27a6c2f706151a5e1cc86970e153d2e0eb83b29e930bdc184421181ca08427a3c2f706a21c2c3cd87890c753d1624480d29e770bdc79d4f1f84b21ba605a8f1f0dd11b9e3ca86e69e87079c2b382309e831e1c36d4f3f8daa1a763c3869c9e7b018405a86bd02493cee1848efd06a13ce63cd870a9e6f3c3431d46ff8dfe0c22352c7970d493c663008f190ea93cd63cb86e89e67075c1da4f31816a023c797c6af0f2a1a8a796c6b301691cce3c3872e8dbf1b7c3a887329e570ef426a84069e53012c7624f2781123c9624180d29e471af405a468d8d1a02d278ac7870d811af636087870d651a3634686b48423020c0c18f14841b1e5435e42098412084410689409e2f02d478b86988d9b0b44035832304751b0e3b786cc8d1b1a34361811c9e43065c08e46cb8f2e1b2a395c7950e553c7e3cb86b09e3b1b440dd4179810a05e236ec6c30ede1b7278dc6bd0f2a1a6235dc7970d753c663cd877e844b021c1124ed381123b4a347c68f0dbd1d9e3cc8766844b0b3413b421d843a00641124f178f2a1aba78ac04f01411de603582d103da08ea349c6930ef13c4e00d802d04353ac60268eb08e1303ac176417b810a05ea34ac6950e113bf677e870a9e2307dc0fc86169e1f0c2c786c78b1e171e6437f46918f1a1a4438f83989e130b5c1cc4f078c4a0ff426b4f058c5e186434083430c993c0e0f8802e8d2f1a5c38d4f0187360c7477fc71b0e0f1e6c3834efd8f361bf23c1c7830c013bee31586709df3015410f47458f361d1277bc36306ca0c0413a47018f1e1c0277ac09503aa061a779c1fd059e09d2778c1d3012a061a777c6050cb13bb61668272895f0b2c13a44a5894a02fc2574eeb8cf2192a774c01700560fba773c36306ce021c0f782cd04e93b961bc83629d730f2c75c4ee38112122c1e584608ca319fc3284ee1817602fc28a4edf8cfa196276ec06d08193b6e3988ed98ede1b0a2b8c5710af6185a76bc0c5019600ba0f8c1f103e6185a76ac06d09161032769c48d08c13b4624a80d29d9f040c25d4ecd890e3b2e0d485148c9f18b43274ec980560462763c0b9018e077a762c067088601da761c6190ca13b0630c862b0c993afe28e848709593af603380eb00ed3aee07783a505dd3ae6044848b08b5148e29186589d6f146c32c4eb58d061962757c089078a3aba759c48500da10941e1840e9d63019c076843900ed3abe231848308b53ab6242843108193aae30386589d530b3c13b4ea783ea09ca752c63b0a8e3a8e3c587578f321d5a750c6071d3f175432c4e9d820604340c24e9b8936128c0694e99821a05da74bc6230c793a5616f85f89d270be41b5834e9d230b7c1434e8f845a0932746c3fd0841) (ReplayFast.packedGroup 6 0x43f612a83550b5a1d9438850f9818643e287dc52b0a8d43e605b82ee8d2b00540128220863b0c7431d86950f2543de0e783b0a1eb020c04281d1030d43ce06180b705d943c616581f5047943be16290e6a1db014c05241fb83f607f430b50eb8ca60c0430b81fd06cd43a603f82af0d6d439e0f6823ca1cb11dc1de84071f121132871c0f3095540561e19014a1c303ec35e50df810211e439c50dd81b603845f450db81ce0a4405250d9835a0d740ba50d781de43560d380d2a1a70e9417550d181de433e0d480d2a19b124c20950cb85860bb2864c4850951431e0f78272a18b069c16383a10725430e2a590c19d4618ea2a4c52b0a9142fe85980d3010a0d9a434c3dd10d1415682a85aca17b17dc85dc6930f212946294852d14a140ee81d83fea17317242e6845aa16f16a422650b5832e03ec0b250b3810e0b3406950b19dc63ae4857c5cd0b8542b6168823aa15703dc07d8ca6a15311c483b50a7821605ea35ec0610d79429602c85550441428e02c802ea14319ec337509f8a76427631a8616a1370abc0f2827f04b1426606880bf047a006403b509783560414095507b891641ea791c1911e46048a84ac1ad06ba0b341c9509386ba3bb2848c29f05e3039c05242eb85e202f4175508f8e021c7a846c37305f60d82845c09f0315422629284e9095119462758650a10f14a42a350858a521a2a841c4eb0a4942063408658a0ff03a4255507d868e193283dc3cb081d0fd63ac876887db0fb400d83f4a0f31a4c2fc507781d2029283ac3c507dd41ce04f816f031141c63af86f2a0df09a41b3506d8a661702835c1d7076141a622b84f8913f05bc27d48918a6e00ba442c61b1f7521be29b8535005d1e8e3d1867b113d1e8e44f88910a12221444f88910a121e8c03c886ea0cf183427c45af810201fc2d750658c4218f445dcf57073522b60ea81c701a521be456886e916f0b7c14448ad88ae13f483284f8910b2214456860d09f22242456c6730cde0b548194885916e2214339866f091e0b542f9488590de180c30e862b110a22ec26f863d0f161d9c45650658c1a19cc0d6866f05aa17ac25080d2915b415c7dd88aca0c70da41cd506184d2170a82fc14b030941761348360a0b70bdc1aa505983de09d282bc08100fe414282ac78d0ed1414e3358362a0a314ac2d8504f802e086a826c083030d109e1e184271db93fce0dc8ff30119412e02980a2a09301541105047835203c47bd504580c213543c18edb0249410e30d8220a08314e42e0503f81b600fc046503d8072106c200903b9f2201ca81cce351c7a107c7194e358836107471a50198082406281bc047014540d61649033891217ca818c1ab020a05d2817c5d508e540b62798e98a0570b1c1765029833a0c5c08e502781fe068c0be81749fd7172c7f5502582ea05e408684f8888b012c2228076a0470bb406884a89f7303cc17645838a823ee22c0c5810b06185a3a4c7230e914086319866e879f0f3c1e686168dd301fc15c834d0dd1407e163901d873e405a80dc3c907dd0eae80d83ab0cb1406e29182ef05e2034404f84aa9f5f0a7c7d75019840e044a80bc0f305dd4056214840ea02701a40d880d2a02301cc7b6cf6d011d403e2e685c69dff3bfc1cc500d8bd619ba78ec20d1e39402e2998558a0130b24174500785920bb2802c2bb1e59400e33e8670a0030ddc0694fff858e06d47cd4ed1836a3b427fec3b907fd3fee2e782a89ff303f40954ff783763fd60478ff38d4a1b4a7f8c3330656185a7f7c49108293b4616a8ed09fdb12442094feb8a66171a7f4c3c31fcf124476e4fe58d92058a355c2830d553f8e2a686169e571a7478a8f2b00e53f8617b834e9fbf03b47624fdd89623f0a7edc4851db93f661848f0b0e3a0e627ebc11f0dba08c27eac11f1db2004219ec0e506793f4e15086589fa3158c2d14f3b9e76044a7e7c4d502491c4e39c8f1c8c031c4c3004fcd8a2e12b27e5c1b50a293f067e083929f93007c10d4fc786960e4a7e2cf491f871a2c37e4fc185aa19ba7dac48508293ebe23880a49f3b173432c4f7d8aaa0fc27bcc0e908de02927b7c3c307e13d1e37782589e87173c15346ab807a079404686ab04b13cae26e811e87930f241e386169d8319e47604ec988663e823cdc0f1094d1e6632385a2867b12b47da84a8866b0cd4307833c8e2b1a7438a46b380d61aca3cbc01b1d911e5603d8f2e8f1f188c7a3425780fe095a3c3c0811ef91e160328f428f0711e4795477f80f63dba3bdc1911f5d1dc60368f9c812301ec048476f80aa086a039c05f00e5096603f825882c701f40b1416580fa0592201c065080510060328400811b01ec04643ff80ca0ffa203c065080d101603284048463018c118412580c2049208fc061023d0486030812082470184091411d80c20472225c0810895023e03d808e84bb01fc12e444d8102113212dc07f04b51dae3c787828e8f1e3c3a347598f1e1d6237ac7990de91a263c386888e731e547bc46858f2a1a12392c7950e711c8e39287228e271c9438947058e4a1c1237dc7250df51b9639286e48ecb1dec3b547638ef61d8a39bc77b0e6d1d6e3bd875a8d171e6c345475f8f361d923a9c79b0ebd1c6638c87528ea31d443b8474f8ede1d3a3a5c76f0e951b5e3b786d68d0f1e5c34347278f2e1c9a300c7850c01)) (q (ReplayFast.packedGroup 6 0x306c61a8c47191e064402286591cba17542e68471193a0bb413a8bf908ee31b462580d918761e52620d1a10a36310475b806700da310c0358c55019202e42ea82ed23bf09146344c41819202e403580670832314c62086590baa0bb41228c66a343004c00f91a120863ada8ccd1cb078234ec60e841708da31bc75b4ca38c561922625c06b00ce0ac41578c4a98770a041428c3a98fb20e416f87d098df0084009861b07e1307620b80cb019202e40368067003e327c63e8c99183a10646518c91239a466432a8683202e20e42548c6f08de0b7c15587d0a333050c2924d3ba3960f040338d3b0a2e052c63e5107819202e41764e7182de46226a6c633233134ee8e583c11a9a34ea72ec0cb017211942544d4d883601b428b8d4c9a77472c1e085171a75394e8838f4c9c6f008400983f10ba20fba6a6c14b1cb934ee20b851f1a753526738901f1c6d34ee69d814b1ca5350625485d10b4934ee010801307e222141f74d25841e1fd268dc78b18073c2c88e43c180ce01b41e08d4100d2346c8e543c1882e032c05c8c03083a0f046a48fcd1a990f0620b918d082e300c20d83c100d2019c68dc5170a3a055a1e0c06b1a4a34ec7be82471a350efe06580b9095107ae0f581e90d150c662b382bf1e5a1ccc203800f07820efc79e8319062a477631c8c0b8d161e22601c067181601a45fe8c0323ba2ffc0a88c0909a2147443d51dd80ce302c03481b7238b055c28b91c4a3b718c42c851d98e621ccc76c8f2d000e047a8ebc5310ab5468e8d18c5aa3ab16942d185310abd474e06480b90b4a174c17651d18e761b628e7c5290a8947362aa90488b1f3c2c187458b8b1e182c2c54b738042004c30d83f116e5472e20b918c9efb00840098f7ca31f15548c751c988ae17028e3c317057a3c8a8e2c4172387210c27751c1877a112a870c19721c146fe37f878aa36f083c7a44f5d9eba18fa8dac2130a953bae3158eeaa36300e403983df0e4e1a6a783c4b11e0d46b62e98edea27718bc1a1913a9fb30bd47ec51a585c20e7281ec3b920794656036806b00ce31546e0cdc10496379a421d195234a46b41a28843236946be1078dbc9157214426e887a908718ac33c8649108646c406480b905de22ac170883e9157004c00f822100da01ac0348de71ab236f426887ef041e2202421d1ab0b26004c00f8221019202e4036806905de210c12382491ba2355c26891af1011210e05c80c905de019c009801f044222ac61e91af100608b4170884290070b8440148aba35e46dc107880f045a22aa8dbc7e5045a1fe28dac62b232a19e432491ad019202e40338013003e46342cc82ef044246dc8da91bd848a091c63651bba10e46e68908308a36f004c00f822101720324177806b00ce316662c8dc5049637aa8dac067188e09240648013003e405c8d882211ba946ce1b4833ea363032c05c8599095946be06580b90b2e12b2722c249202e39126b7c2491add46b61a391a4a3572034116889c983b01b40348067193e30742688c98a3530b8441c51a78b3208828d2d1951d812026441822d101132260348067183a0c5c64451a3848a31c28d0c013003e17442ea8222a33f05bc0c2519d819202e4177519b86f20eca8ccc06b00d20e2417d833ea32f09241238dcca32b13b48c6519380da01ac8c8c5310b19463e009801f0441463606580b90959462e035806906fe0cd2780c19703323c028c4c2fb06c5461e1dc841907fd461676b840ea307124c20751818a7217228bfc57f21cd45f62f485390b0d45ee2349179878a116a8bbc6330ce145d6279817aa2e73c4411d517187a6185a8b7c2b7046145b6084812aa2d7038c03b516980aa157a8b3c8bb0c7d459606988ad01d2458e0c3818b01fe05ea8b0c48f0b720f4c22e515f80d2019c0ed8156a2bb01ac11e802501a5456e3c587570a894566318866ea2af187c31c4fb59f6a111a8aac3dd22a714ac2a251038c660dfc881430da2a61d6c2a385fb0bfe18ec786830ca2a71c0c3c8830d22a317f431d514f8caa3d2a8a6c1a72165452e0c38185009e02928a4c45708e544de2989136a0eb156c2ac805920e9451e29982630b8545162ea809f054d450e1f183e9005d45066278df3083637d289fcde11bee16a46ff513d8eb21dda89dc6810c9544e670d8d09050238b289bc5950ab144d61b48670a267022404284fca263009411d512f887e031606280b70959445e18286168c9b13ac326510983b60ed23dcd1090f711f6604480871fd6020c01380150fb11ee63db87b88fb3173489747bf8bb219d23d6c5150ce91ea61a387bf222e1eb43ec87a8a25f11cc24e83f0a25b0c2c883c7050f2618f23ecd10b0fb11eb689283a7225a44a43d68025220d44b689282d72259441e8839049223544b63119112a257020c00a8087004a088415451298c36449e2e98658a24b020c04382a70546174c34a51238a8e44863ad8702a23f1e2c31d511d85ea0c2a88dc083010a0622885c083010a442a88cc2071e6f0bd479b8308a22f0d1c3df91090f5a445631182dd222718ec83c8790a2233c2c7a4510f8f1a18ea3dbc7b7221b0224042850909f9442e0eb81868f7f1efc884c083010a073c0c351078106021c04282a3074a061a882c015004a086a881c67d0ce515be2b78616a203020c00a8087004a3b7c87fd0430551) (ReplayFast.packedGroup 6 0x7ae18c8003006a1b4c352811100da01ac034806700ba062c3ce815709b613ac3d987bd0962188431c87910f121cdc3a2842109b20f6407b88630d0e07ac6744bff988246525fac0131f912fc618c884581ba06ea1d4cbfd02ad0c6603680670006105c0348b5b18f2306407b83190752325c4228c310322047c78a86d523962fd406c8bf097eb019c036806918322fce0c881ba97e32ff45fa48ab80fe079c343486381b2023a422c06d00ce0ea40a88c968753019c0368417098e138c64588450752019c03484db0222055a1d4ce3700ce01b45ad865907523b1c33f8888908b105c0368067098e322c42288630222062a431c1d11155211620b84238042004c23783ee86330c64036806719350f06033806902ad0c66001806700da01a48e58319186204440ab800300ce01b463c84170192136c32384230e6e1e4431f83c10682405c42282e118d10f06033806d0a2e3264323851f00d230640c8806b18aa2d6c40b8317190a407c63480e117fa19645fa803b18110c66033806d00d2306428e85211932133c64b4003882e032c05c84ad0632000c1e0886300ce14840a58bfe90c70f0418c800300ce148461543c186322fcc00183c1082e019c0ca886316aa31dc6038c0d17fa2fc2606c6ad01b200fc0474c0780ce01b463c8069182a135423e871890c70c64001806d00ce218c0a58c0697fb147c5fe86589813032c06480b900da019c02e801f095217542e6846504ea325462f8479056e1e5414082ed18d12ff606580b908e212a2431c3c100062fcc18c8d43082e01a40338c0917fa135460688631a6d34f60db806700ba34f435c90dd01b22fba69ec2b11a7935d623e81950e31350e18c800317aa019c0a58b469a8318fc649d0bb0be9218e03386190c8e19fc64983dd11023eec4314d3d856e3172691c41700d2019c5a48c1f0a3e191c69e4d1380ce01ac5a88d3c8633000c036806b0632344c6fa814b1a4534f669b86589a270c64001806d1a26472c28f8d3d178e196269ec0c900da052c6a08b75186a34f26a0d0171a7b09246954d138632000c20b8d13181201b46a186471a6d344e68980390632000c1e084170196032405c806d00d2017400f8d771cba34840cf84a91cb236b42ea85cd08e211e406e82751a0a386415b879505020bb47134d37819602e46a04d29850a0232690c5212319344e0368bf30632393c001814b1a6d2dce29885588f431e4431f431988360f045f98003082e032c05c8d1316e612b40358df309aa067c23e84db00ba14846d584eb01ba1e841248889063231f685e863e96e7105c0018bf3083601ac0a58b731a4234f43238c7d049234a2689c0691aea052c689474f8e6214163a785049adb32b469cc249196131f68e98c3ba33a30d61d386588e331c642824c098296000a602cbd509592fe65ea918c97e7105c001918d1c6e31bc5eac51f0cb120e6310863c8a3709246b640039072105c28d80032396106c20e8bf3082e2f546ee4bf380d62f5470248398006472c20b806d00d620e4704841f17aa380a41cc51b0006472c20b806d10722f5481c48398492000a3e8cf0f0c750b8e6fc82491c51000e28d83c1082e032c05c806d00d601a403387d118c631e46278c1518f611f426684190562067c63b91cb095211bc5f8815d0f4201740ed883905be0b8c3ca80030d791f468e5851b0782140420b80cb019202e4036806900ce004c00f8bf316be31b464b8c1b09aa12a460486550baa1734238852518fa1f4413a8c0517f130260338b5f1f792fce1e0851b0a02105c06580c9017201b403480670026007c2548bf316b631a460c84cf1812196429285d50b9a11c43e88c7d04ea30145fa4bf38172105c06584a90a02019c266841917aa30d46338bf318131a0c8d44bf380ce0324009801f0cb214942ea85cd08e21f4463e827517e630167d98c3a97ab31bc71b8fbc8a37105c06580c9017201b4033851b17aa301c5a38c090832301480b8e371a5f3ad42564bd58a36105c0648bd5083610745b98d39231a405c71b8eb497ab0324036806900ce34bc75d81568a37105c06580b900da01a4033851b17aa31e463d8b55083231dc70784ac97ab105c06580b900da01a403384ad17aa396c5e3841f1c1e393a5eac41700d2019c20d841d17aa3944707ce370a46057228dc3c10a360e9c8ce4d3b9cf6107c7424bd38836107473f451b8a02050c29291ca8783472c69d851b17a60f0420b841b083a19ec5ea80cb019202e48f084a8878334ec28d8bd3083a106c03583c11c0a37761248e34878334ec28d8bd3083a01ac1e08dc59c1e092472343c1878234ec28d8bd3083a01ac00f8dc51bd647341238dd49b8b0f0469d851b17a61074035801f1bba47341258dc49bbb092428d4c9da242152a1dfc417077d2f566378bd497a7146c69d806d17a6472c1e08bd900d6382433d801f048e37743b7912720912f4e28d841f239634ec33d84170196032405c806d095232745e991a12072478674f82eca34301b403591998492380a64ec0b9082e032c25491cb0cf631bc2368658991f0074009811898970b5c12491949883091c6e8451b882e032c05c851b0951307664d84191925146e8e583c11a7630748cc851b186b01b40338b5f16b610645ac451ba342147428d8417019202e4036806900ce017400f8c41192e))) (q (q (ReplayFast.packedGroup 6 0x7ae26f887a80bb302c31d4003800601740f5806900d60f0420e8d61083635f420b8b8d0a350f060348067082e01ac60d8c110832305c60f8b8d1826463c1228c0e8007472c02e842103d6000c1e085170a42105c035806907f6108c0ca8d851ac630246b7442380d201ac21143fb8a4201a420b806b07f6108e6a78d55181209246a843fb8836105c035806907f6108c6ae8d7f181209246b4442380d201ac2118cc9198a30241248cc687f7037401a8ff6878301746918420877f00ec7fb405d800607ac1e08421171621a402e83be87f31a4431f422f8c8e13ba02ec3f9082e31bc0a88c0d007601ac033805d184a064406c8ff680bb022c20b806700ba08bc61490dd05620fec0cf8c370a2e470a1fdc05d007601ec07b83fb11571a94047422f807601ec07b819101b208bc43143f982a203dc20b806b00ce01742118bf717d22fac0408477077a06441fc8bef01c20ac43d983fa87f3105c6378c0c845f1a9c3528f1507f6047c05983f9045d21a61df841717e91e7e27a8176877f2e2c1e08421000607ac60a8869239605443cf88ab01ee145c5fc83b900860efc0c8806708ce3084057847d1fee2fea610c06b00ce01746108c4d045e2fba610c19101ee01ac03380e11fee2fac6258bfa97f30644035806718a6319c64882b101c2135423e86bc9157105c0338b4d1cba2fe2434c1eb07822e2c3cf8c150842054400180f700d6019c02e8869186211dc1de88ab18a630bc6338c83056206440708f92915703dc035806700ba010c6108c25185230b4158819d20520c5c34686bf21ba1a1c45581e3184e3dd46114c21808603dc035806700ba06446108c65189a40a418b82bd0d7e1a3434388ab01b2078c62e8bef1eea30f2610c19101ee105c035806700ba03846198c51072e0acc6104c3381c2064407b80cb01720174158868d187213547e68c88986301ac033805d1866315c6358c87032203841588397184330c40df486983d60f045c5879f182a10840a8800301ee0324035806700ba007c4348c3318ae323463581910772010c07082b107f61b2c35286871156078c6308c4518be424c1398c21069642d262fc27d052a02345fb4c398322038435e4bfd8436157a434c1eb08420f045c5879f182a0544001841717fa46343cf815100ce145c28f84eb10d206440cf8c3690d321a432c84170192019c00f83bf205e173413a8c5f1a6e30e262fc06b00ce317c6898c5a98bf0ef423b806700ba08bc69e8bfb09aa35d2434c0670cae186c5ac847310d12ff623b80f7082e01ac03391cb0a2e2ff45b08b4d16a22d4c625c19f09aa038415886bc8f3f312c0408417019602e4033879f08ce2d745fe84ac9897020403d8417019602e40338b4517ee397460243fb8d7e0fec3584c318daa1b4478a873907f70fec08f4c1597160f0460a8420985703647f94c199db6101a60ac41700ce30245b18c0d882e032c05c84a9095a441c28f8e9e9813032c06480b90c8e405c8e984ad0b4a301e30d8eb49717301c0f5841b078210840a8841700d62e2c6cf8d9b231e36445c6824b1b2d2e2e60381eb08360f042108151082e03246048c0d171636d4323901723a630d2606c41718de38dc61d4c09980e0f042108c0902a209246d48247231e364a604cc0703d6106c1e0842102a209246d24c0783d6106c00183c10842105c06580b9180e0924256819101ba00d407b8517181a30247fb8c15063240a4686901f19f9305606e80c901723c5436a81bf048e0e541778cff1efa3372604c19101ee3022606c19101ba108c604cf1d063240a46a44c07832203740f5841b000600d41e080f7082e01ac8c68517180e302418c84231c0d302606e8f1c980f0f0428b8191000603dc0f5806b180e381c78e8318980f0f0428b8191000603dc0f5841700d6008400983ef08c63fdc6758ced08ee0ef418c86bf0f671cec22547198976185a1e0c003022201a40338157000604448e5915f0a3a07ac1e080f70e3207ac20e80c900d639147064719833e11f426a83190e321b1a1e0c003180e07ac26883c10f66472a1e0c1110781301e001811100d2019c0ab81eb082e032c05c84ad00ce147464f84d50f6707443d9422f807601ec07b819110c6036435386a31e2a1a2439c822f02392ffe290815a971b38dc63780cb019202e469790168f3b118c25444218842105c06580b91f02019c0018111075301a40ad4319833e135408f41eb863207ac20b8d208633000c034831900ce04440ad431983d60c64036879d171a0ea471f806d00d6379c123918f1ba10ea65c681eb063201b403583a90492382a5fac02100262fc623183ee87531e748c783a8971b0c640f5879d00da01ac0a89039171a09247044b8d80da01ac20f91988f3b0e948ce41eb8632000c03681eb1b5a1e746d38bf1220e0a7c0368b8d18752fc6036806b1b3a00d466b80d717e21a9c046827d17ea091c6ca4bf180da01a46a980f700d6367478a9029203e36c23cec31903d61e725d3c6790cb11e76036806b04923672210c00302220f66034806702a907ae0f5819100d201b40ca8d810006019c08891c483d7105c06580b903d612b21d4cc4b00da2ffa0f5c31900062fc436a81eb01ba00d4036841700d601a41d48d5f174e03dc7958bfd1c110ea60338111082e01a412383a900da004c00f9043172d) (ReplayFast.packedGroup 6 0x184430a84bb0abe05ac7734bfd805a006c29a8bfca457117c246848f210148a629685db0b59268e31186211345489e0d38184a44b0d8c1b280872431488e042808706c9488624a8ecaa43f0da418b8361095e37e290ed219005e486e0b591d2a4330c04181802ea42f14dc0ff520f86ca0d8c043860f241d485616f899e9e1f3c3c239521388e603a42565211858609d2907c67d06f23bdc1b2920d859e19c2875c6210c4628d26bac16f110a114c32e866521d635d477b4c9f86c2327c30b520b8cfa0de43395209878a1172903c61b060214dc30b520583a60eca8ccc3732331480e1038308a40316342c491ff89263b728fec0cd036a3bda701c5d11c05456e31782fb22b538d671a80d2a3f70bec1c48362a3f3094c8f8c2fb07120d82186c21323e2132418651f7840e416a8f3c5d90bed456e1b084af23cd2fa63188be8a10319e48404d499a9219f48ad51f585be084c7ec51f382220c3237fcea50f1617fc37f51f18426430c8da91ef8bfa46e28f6c04f014147ae1b48690a3d3448484351e7868a31ba8f2c98b20da291a8f1c52d167d478631a853d0c2d4736308860d2399474e1b38363059a09d28e6c2370b21472e1b48364a38b184c1b051c39d4618e28dfc1112239435e86b8548a3530bec1c28360a343186417d862f0c2d4676380905a9aef35dc13a5199868231ba8c7c207050d1a46348863aa18343048a9517585ae420a8b8c4b1162135de29b8d76a2df0bd48ee516b8c0618142c34c979972135465f4c95991a325c2478c94a2b70de4643514780323d520b8c171071a13ec30686729fbb0bd47ee5063836e418a893c5290c3e3a9287fc2f50c4e1a2a86ec22d07fa379a448c5610ab60fac4484f0986d23c2286bd121061d11a6227816f191a13ec30886151dce0d8c2af82cd08d209d40c38e35003e4532864c4df09c62b3a85cc6130ab142d627b8616a13f084c791cf231d2d421631e878b0eae3c2c2a484c9061d40ee0b7903a9c6b025471a5083836e0e72840c62b0cdd41b6109905b85ea0c22822c3d122e12c4e26f8b12a0773aac27d5037891e034a816c2fb06e60d8a814c60d09f5408626f89e09ff303a40514ff786d20e627f9c4b902e613ea7e4c48308b93ece1c486330ce53ebe17d909e9f270f2c245845c990f321c3394f7d89622c2a7abc36706c206b40bb4f2b86920552791c2f5237d3c7624184ac9e3718b42c84a099e9a0c2c17a8a089e1f120c2304efd8cf234f277dc00310bd20c6001883090bb000c42e4ef3a3aa1582763c2c304f53a9e014802b04f603442304e07819a033c7034e7b81da01da72ec70d02c2416a72cc49f01a5394630c867f0cb1393e16b839c9c8b1d7c3b94e378386034a706c3891c1938d607881869c3319ec8ac4e0f8cfa19ba02ec52d0c3e0172706c6330ced382e31885310b2138260fe81ef0ab5381e13d802d08c1381626f84e315a9380e1f391369bbb03c42564dd3a37e18fa6a4c3791a912dce2c98b729b831d9c3ba85f49b6b14ac6324db183920d1c1d843f58a560fd48aa4dada11e0e726d5c52b1f4d36a67ab863a9b4b006c1104d9f8c0619626cec20f0619366e610815c9b2b007c064827a9b0b0b9c1554d498cfa35226c0c619210135f682d8efd1e910fd61fa85b08ad30ff42b44d7783de157a6bac0c9005d35be31290849ac70f9c2af4d618e0a0c2a68dcd1b1d2d357e45d8e969abb0fac10c855e9aab068c0694d5380c23c8a3f4c0030fd1354616182ee9a9f07d4165827a9a9319d43398631183d350e21785910b3934f631586729a77068c0ef4bc986922f2269bc1b302551ba60cc86e8877f03641df4d2f8cae43fa694c19f2089136631084d88847173c2114d23807a34a25e9cbd31a7534860cd81649a2707448414d0d81e6432267ec2c721ad33b601d808c84af0ae412b478788ee1e1a3c2c2bb0f091e0e03287828eff00cc3bf4c4b83ee312a3cfc1af0f3d218e01d886299d30b2475d4cdd8b9e451a66bc0e91f5d1dee030877a98bf19f462f4cc98b9641b25fcc1af17f1328e33c8ca2998f011c8b54cc5835e40b264fc5bb1de5326e33c8efa99330b2c7534c9788be117401683d1113e09e264ac6550cde19d4306835d09f532460b784fc991b05bc645c4fb0c2a0d9a644c07d00fe416a635c495059e034a622cc6b188a09246e94c6b848a091c6354c878c1e0d82642c21305151f7e64287db0b961f7a642c5d30b9e22c2641c5930c9619242c4858705a20c8c24884270aba31de0f6823a98df0bec19b4c65841e151a62fc37f22ed3176105908698a70b141204c518052005c11046af8d5e0004005903a98970c8411f4c4183da08fa61cc5330b96156a61bc0b3080930ce85c85c2986317e485d863e985f185419d4c2d9e3601ca613c3b9080530867fc815e983f123c16785bd0be5306e0f3916e982f19ec3394c1580aa0462608ce631cda16a470d44d989be12c426c4c0f8c6a14c42c34c0d81d60bba604c54b17f744f42fb4bf9821a45d25fac047088645aa5f5c0e3206d2fa630b83c9171b14f40174b8b8aee460a257c1f5095d190e2aa8059043e169414b86430cb1238e6e082491881233e810839290d3173429f84550b81146e28d88c1041e233a28dc2070416238a211c269054910860e7867d07610fee162823c8783187c294915b0c75)) (q (ReplayFast.packedGroup 6 0x2296452926d0422183c30a926b20fa12744f68aaf13122b7c10982df07ba49c6932854aa4db084417d82f30c2a49ac24e852b24de25ec4a5926d12dd49be928852b13be26944e5926d896218a478c9154a4d7142444f45698bb615a22a4c98b13de291c570821305ea0f742a451d38422075c8e98187003241da1d4c1670751499e3169266a4d30e141c38ef4a4c714ac10982f524c5499e33f84e7243f165c324507d8cfe13ac83e437782de0d8c1ba83771deb2ff4108816f23a63bd400f80d3089e141c6484d79992a35e44528afa9af335e490f526184ea007c86b525f8296062a90fcc95162212c4598852b112a497492591e513dd35e664a821124362ff430c862b248e45bc8dc849d1af146e6108867b0c3218ac8dc838b243d49761c6816706c5495e1ee8acaa497084433d8bfd23e20e248bb82cf21ad4796523925d23c9487e0b38bfd21ae0842906c37906c219ec1d982c31f36482a8f7c49d12e546e664f8670a2df059c33d860d097600848add0d721d70e2c9068360a1af128424c80d2992b084433d8bfd02de14241b191d302e2324481d838b003e325477a8e5901a5427e522909f131142168f78546971b14ec5c650838f42151a2a4d1b90a912786310862314650c0637a871c842308444f08301231e05bc590430193c20844590830113c208444f88ab3131a05bc8fd8b1321d6292417a82df21050c064f0830104222cda7eec6fb1d2138d639286a28f431d6c3d04b39a2b618fa58bc62322dd278659c89e1162e47ec0b7820f164a38d43108b08962f3f744c88b17149a084c26f8f229fbb43ac2958e35042625f44a684df096245ba71ad0850986131486b49e193c247ec0b789e693c327842588b3909be18844fa852b127e269c74b878b1fba1e0471a89d696730c0459e8993163227dc1098b39149e47ec0b78b26a42b295c4cf921505ea084c7ec921f061138d6179816f1c69487e1b4870306ca1be4902c253050d472e31c915b9d4643ea7e1d20501a53bde1098b3985ea14ac2588fc28603495c18082111641229630c91ca8603497c592921f24be2adc4c882df060227d410988a522b6293417a8fd923760da459c8c9b0be23bdc0b3926086030c0430c8211239719e49254301a4be2adc92f899105be05bc4fa821322b638d4526830123963f62282c50501692fee1708bfb21f549963ae87570e461dd491ac399246a17da90dc02924353f0e3148fc320b5498e345875521f5498633c8d3d249a145292fd257130614ac92b915b1fbb279c1098b09147e416c3148fdca4bb18a417a8fc28137026c0c552578c32084433c865924ae175a8cec2132339496e29585ac8df71bec87d51b5842646d414586fb8df61d72235c46b030d49661079120a4af19e430c865902de396471a8615060213fc44f8365011211ac289838b030e210c0e680d2a4ab48f42fc5121a0b6448487d525385ea49461099245a37243ea89ed13d0bf10c0618083592489493e29686270bb608b42b5524d8cf2326c24a8d3c9c6b39645fe91d306ce0d8c00f82cd071a38d272cc511089e13f224bc4971cb1448e8918308a497175c32c5247a3a60d9c0149246a4930f3c20a5247805a12ec0fd524599360b3c13a524385a645ca920c4ed247f1664651523d8d261c82641c531190548ee06882cf0f5948e61708c308f5b19f43d652378c6219c291ac5d906d2326a919c48d08bd48c616e85f6a45f120c22f522d85ba30c290fc16f231d48760298188a41f450c2ac520785c217da8fec2df0bed4326014802d0975417e1f4855c842308448648ca31dd619e44428af302de054482f50c98cf21664864515b8712456a864c88509491dce3a9877295e300b490342118422275c864816f15e2463e1bc920e95e32bc41088b02a2d3123422e4af1842243240b791fb21d625dc54d8af114560b7c26f82f5210718f4896879302221c8c8418184a1930844579509d85a608ea82ac1e50d121bac7b44ecf83de4842734c5310ab9399626f8af09cc306140c480e50149396e00c802d07dd392e30d8531213935e6001884e9aeb415431d4c0b8c3e14b460591569a63174400d809b07d63c3a5f4c2dd231d199616e82868cbb0bd4311831a88d30b6c1cc426b89c62872108c8850ba208440b7826b0cca0d8c1b286150c260c0c04384ff1aea026c1f5916903110ea606091fc84d717442348c90842322142e8861b04220f941f383eb04d63b3c062918d243248741d480291c122fa42d1426b84220f9c8c6826b2236221433e821107d60f9490e92070c660d221d4d219243a0d8432f920684d708441f384ef04d6019c1d4426b87ca0fac88d922f110a0f9c6bb84ef2432487401492070c62197432f865b082243249128361245a059c135846f0316073406984831a6235e47308e4b1cca396c7348df901ee487c2b38d28a45f0e2431990c918dd481e01484bb240d432603584af217348641b04d77a19248ca5fec085004a474a108c8850ba219f49188bfd1aee35342e8806900ce007c5fe8f0f069248bc108817f02b6474c21f90b8a46317448c69230a4672b9c26e8b18a4632ff46bb522da12e04ac0668ef69aef22142e88f0f245a020c04d860f0cbe35dc1b0522f82ba055421f81810ab2184c8e9522d8ba23c3c91680830136481c90e4d779aee0324135921ca45b) (ReplayFast.packedGroup 6 0x17c43384815902a4b6a505c2e12225254633d852491e7205450a836905c249541cc4815947623cc1a38a5714a6288c4d588151026188427086390f163c2c38692c706d20de4964839f141603a49408f4912a23f84100825305454b1e479834714ae294c51184e1259a19ec1d982d71861294e479834714ae4b3433d88151026128c9648a3b0c4218ec3c886930bf20b5c1d948f3a59a205440992dd14a6288c274849b25be10844794a53a5ba294c28b92c7259a205440992d725c14b1e966867b102a204c96392d787060e0486b8a30a58f0eb4742d0350ce9294e96b8a571476138420b92cd25ba205440992c714a60ff497284130b463a12972d2cd0cf64b8e2868524a58f18c497092df0a1a4b1a970c6310cf619c460b83ad0be2143c7cd52df87064b240768d9aa5bb4b5c52b92dba5b61ddc3c6863b0c4228ea96dca1505c217e296cc5d90be94b5e33d862b0c994b5602b83eea5a7069c16a80f11e894b369668a45182e069c33d866f05aa205440981d91e894b4633882cf21d60d940858176948b142452252cf83ba4b22966c62b14ae4b3450a861d0c0606dc33d863b0f261c8c7b289510cb2175451848bb917618ea966c1d711e54b2e22784f8a1a30b2486852c987060e04069514f8cf60e0433882c9229d4b1e2448e0ea58b0aac15482e504f536160498d84a587170c64c8590a5834a7c17652bf8106022423952bd810a022427f52bb97a6328219dc12706754ae6306860f021d038e07180a4a56f15842ad853507dd4ad6309860b06714ace365869aa563075c0c552af8c6a1632135c26b149d4ab629b82170ab53826704827aa55705b408a8188a5530bfc0bd5225805e05ac91252a7a3661a42952c255050d4a8e26f84e315154a666ed8d090506386a945c20725153726042808706cd33ee044929899e706d41b14ce199c2385467d82831ba93386670827f050a33ca670cce105023722174c0b901920ba28dcc16d23714a861618276a53f0b0c16485c29ee714cc2ad8f73253b01642ac529b835a05ea827c029209d4a661e2802ea52f03dc08f5295859a09ea949c5a904b14a461e8845a85c70b8c63d528f866e04fc19f528d85a208f2870c4d521c14a2e234908f1e914a261a4815a9daf12e40b68ed722d213fa76bc4f909f611740b68ed6a50f05a427d52858c1a4802925c63524fe185a8cbc03500e51d7e3af85ac987f492c61f91971b7d4a0e103824ca503081c7a44f738a66171c7b9855aa4ff0bf493f4f7980a63de293cc1b302b9492e93c924aa4ff0bfc017527d85a608f293dcdf91bb2091c63d52798496091462752778692399a93acc7f1c5a49ce1248dfca4df062c0c481c302f549b630a8336a4c3138c531524b9bc6465c63146af80ca1aba923c16909fd040608081030c2d486e2c9862d0b1938de0e68e36a42b061c0a28188a41b32843bf8d10a3df0d1419b46e983ce1ba28e9c093030d46e625c84faa0030dac7ec4ef78a66173c13485c31dee05bc645866d06c93bde77b90010a66173c13485c70112170c04f8d5d228a115415482c9042e0bbc05c80ef005e05ac0c34ef78b9e186c7de8ef6a2df1b9c3684ef78b9e14cc13485c70b86123c22d80211dee024c87182a6a13f19a430b4ef78a66173c13485c30b8e123c04485ed01a60e3477b50018c363fde2e78ede86eb0dd48004ef782ce0d9264ac89f192231f625b845c87530ea410884a104221a0c0eb837918fa0ecc30790070ce12ff6164867087530ea417d8bfd042219ec8f8838922ee4974167926087530ea41bb82110cf6136c0e8849d0a4a142442e4aaf8c42212a4c0c4e309be25b242ec4e309be2b322a4c4650cb10ea61bb82110a920ea44c084dd23dd0ea62a4821106ee136c24e8aaf042219ec1d48ca28a9321742a48a03157e48540b78b308a93084424e8c950c2a49ac2a44c958422127464a854890bb084433d837709b6328c24e8ef710ba0ea668990f50752435c2cf838b0be2326a77bc211093a3bdc7fb861505e649ac9374ef78fd2000c4038ef710953fde3158619192a3fdc8dc92469fef325490d8bfd042218348b79246993b32741844aaf80061f32452c253114926960b784fe914b11242d847d3933a084c500446b8a5616aa1bbc7d31fee269410887d30d06075c45283770c2a182432c85d708d62aba1bbc377155d31f6108868303ae0de41d9918f02ce442c1b082c304ea007c63e85d70cb2180c9064c7da216435a4d2c2110fa6269430781d7114a1a0c1bc83b30ce20b5c2ec8c7c9fef084434181d71e9f0dcc7a749a584221f4c885868303ae229492e837906c20ecc12982c304ea18fc00f878b0ece496c2ec8f9b0ce90dde0b7837723a51f4e45287d305f626947fb8aae934b1f4c17d82f3114a427c4d292510a56252c3118b17097e43024d2c52b134a188c74b90c10f1612fc3c0509f8fa63fde30a926b04212abe84f89ec8fa732544528aaf0fa627b418689888fa749742958ff7127a1f4c4ba863f0f161d5c8a984bf162e492c4a54ff78a560b7c93682110cf6277c31086390f221e4c34987230bee17642ed8ff713d549b610990829fef18c47fb8670955f229464a89bb155e25841098b38a3cb18843484d798c6a1622452cd79114a4792235c16f08d613fa8f2c2fb0c2a08449358b3113de14ac58884b123c9)))) (q (q (q (ReplayFast.packedGroup 6 0x3b2a9bdc0f7024107a60f181e906113cde3118f36a6f327c4105893ea6ef083c103898ca6eb17fc184537387660d229b8c61b0c32169275ec61b009608840f7821d0cae331c75e82a6a6df05bc8164fc394763f0a7c8cf9121754c4e23380e926253c660eb85248a8b3c642a2536d832a0efa9b5c0e908de412a9b4c19d252d22ee31188baa6cf1b1418b871706dd4d9631a833ea6c70bdc12a8354a6c3173c29c85c2a6bf37f46bd83171c9935d629685db1ae94d767a992828ea70bd4313822d240615ac3a986fca6b714e42f385c28f3f03fc3cf46fb8df64a929acc2df24c93f7612a8fdc87a30f442788460a6af0e6489ac5d922694d562f38586a6a7083c37f53518bce317a9a7c5d30ab5320e33c8c9b19064202868c49521a14d3622b8c9099e706bc67951a38c62179c2c44c499b8e468c6244dc79b8e09241238dd69b8f371c1258dec98b7091462d534b80be037c15780b4a69300b4012801f003242e29a3c1ed20914d168408fff1935038e02380e2a687014483b5341a2aa138c8e150b5a16a0d9a99fc6230c754cf62e7826906ca0d84309810b0f3e171a99dc5d10ac14ce607f810309f54cde22983d4a4db183493653358be612543395333859e09ea998c627045a0c6a997c48508254cb6749836b0d2d4cae6ed8e2d048a37f2994c67d259219ca993c0f10a494c967ed9323803601da4fec207041627f2990d3211352081c4a75321841e082c49a5131a262034a788c03700e50c9e120823d064e3c4298fc0bd09514c7607d811ea63703ec0b15319835a0d7481244e189c2188431c8f0d24054c5e0fa85790479088e2aa8222a62b07ec7765313890612a22b9c5730c2d4c4618b8122a61f1094206530d877a11dc200530b806601ca984c6230c422862983c0bb019e12a2982c48324110d4617c8350a60706bc0ba4ccf80fe01f4667454f8a9e088a980c04b0442086c97fc5d30ab14bf62e78e50a5f703b422184ad198e12942418472a5f314c42c9855aa5ef07d4165823aa5eb03ac7ac52f389160f2c20a479988761e628b4c3c522d138462e58e10a5e312042f2431f80c2018c18f52ef88ae13fa976c50909f54bae1698240a5d3141c842c48309f11bfe37f85fb21091bfe37f863a9f8b0bdc7e2422380b2088a3a6c48d08b5140e28181630d961d32973c5cd1b014b9622c84f8a5c337042d5507f88ce41fa96fc5671cbd4b76137826104213c960d1808501e23c9296bc1a302e94b362ea82eaa58f3c4411f50158afe4052959c03501f203740b192b300e54ab66258415249200b4193823ea437067c2679296a30f11f48c3520781da019c0da8f7aa357021c16580d2a17711dc1de83fea0a710947f4501181f2063c0b14fcf883e40427d3c27704e607f42e04ee5832a2112729c1050f3d39260cf8fce9c2314cc2e148a191421c72700c6211ca5349610791ba985b03743bd8035185931e629c9060975b058444d489f8c1e18340b79053113d229e2de845c91431c3444d489d8c1a352427c489b85ee0d42428d0bb0c7520a617b868a8feb313c2b38c7886370be41b5831a89a7094c152431380da01ac0348635255e184c19f41eb89a61fd400188511086229c44e81eb0b2a226c1078313114214ac87d8fa70eba188c382880d1e923534414431389a6179c189489d8c62134a0f5c843114e1fd4269806d00d616348c985271136083c0f5908290f714c4036806b2435134e26988a7113a000c42887f52482226c294820f18ca1d743828f491052353482d880c89a7227418985d90c3e18ec3c8869309a6481c41f44d38626032c06485f3113a187c31d87910ec6176426991ab0ad614a444d87d78b96159630d8ede89a70d048c54313a5ae349406580c700d618dc724889d0c3e18ec3c587910f121d8c3838c5f0cfa20348d58bad0bb62284189831b05e60be441483791dca1eb4700867509ea33242ce43138bb622846928c5f101a19f41b486710c0621ec7fb80c9017201b4035806905da1f5c16e8de71ab2159426983130f012eb662f91ab113a01ac708856b175a167429688a10b963b7a92ad06104d24712830c5cf20c13926001885100d601b42c58595113634948ed8c5f0a4e203431192549a4b01ac0368e491c16226c2c5800310a2165c45381eb255a34944064e49907e0b8405c80c905de227472492cd1086229c2d1861f0c761e4434981eb258d4b3696692d79086229a966c0b901920bbc035883f05c201b46f380691ab24b34268887aa59b48e441f52c785c2392403692c7087e38f2963c5670bed3926036806b1c9238fc2b38deca55b20fc17080b901920bbc2a1863700d60c4495688a1258e46ac2ce8deca58f01b4035853923b54ab6311852b24ab3e9c3fa4d2580da01ac03486351a4a1644309833f06d218fc3c98c5f0e463d4441f4d258bce22842958d25210536c63408db0a3b3027c8174d5d8baa3572691c0db1a4545262e691489a2719fc6894d0d885e3432676c0d919d923ce33c88f2a38f174c956464d8c5e19fc1a2864c8c8710dc3214f0180c6471a346c0610d1936b60c78f00875703a41d54d3d80c24762641c62d1905294e0c89296948b36b47a64a3b85ce0b940694a3180ae406a511c37907660b9c8c748f38c5619bc16a8d3c902b205424c8a30902b19ec479881514ae291469e4a158c62) (ReplayFast.packedGroup 6 0x32fc2c38b8b00fa001c65381ab035a329465a8ec5062e36c2780cf0103663292780c1af194e06d465a800f195a0c5c7b58db18dba36c22c3c47d0b0e32e26d8c00f195a07e45f38f291956078c22180cd046209142b18cb1202e36c42d14b8b83f22f9c0078cad00c6063405a8ed9279e32945c58cbf036a06bc65a8f6b194d2e2e0fc8be727c632a40078cad1d8a42ac0d68cb517163c02762c1f917ce063408f8b8b899e4f5a0fcc00f195a07e465a8cb3203e34e22c3c48108f2330c5c58cba83f333040078cad031a033415e81f9194a06ac0d981a5194e32fc654807d01ba161c6588ec51f561b440df4fab801e32b4031818d21be1ce465d848108fa330c65c842f17170f2c5c54ec5872a405a2c3c00f27d907e60078cad062e063406780bb019a2d940fc8f6b0246329c0d78249197e091c65884cf09aa32ac7dc8cbd19720a742168c0483f3003c6568317057a063406686c50e2e09246589017072a0dba0fbc1fb04f506c629c85bd0b11030607080df19524f8c5f34071a7ba32d2007c071194a4f3c0074071818201c400741298d8e1cd420240c1819a08ec00c80bb001e01dc21880cd04824ff4066823b003202ec007807703f2090422186310b0d01c60388cc10af215fc6618cb908fe0c449f18ca9019a110c9038cb5281e03846598fab196101c605d80cd047a0064762400f819a2f9c00790e7048232ac12593e9196232940fb9016801f33045f3805f031a02ec06685630af215fc2be8cc3197211fc0078ca5036206ac0d28cb5194e32a4160807d01ba40f43588cb71e6a01c411d92f703c232bc12b827d05ba0bb46584071818e03045b2823727d20cb409490a31955003e6608579198615fc65c847f17ce4f540078cbf036a06a403853d597ce02ec066823b03da32ac1258cb105de07de5f38cb3049632c41d2839f00e307dc654400f997213546618563031a0c4409186c70e6a3fec20380710016003c34682c105764f5465a54119db6048a3a7c4cd0e9e461a8bfc42d1da93fee26a8404874f10fc7c041f799822f9c06e8cb5031a02ec066805f16ca3fec1888c7704764bdc1208cb31956006401681f903ee32bc2b1857f0afa15e412586171972330c658847f27e640f434e8cb71e22105c80b83ef074e3a841764ffb99822f9c06e8cb5019e2d948bf8cab049632c46598ffb1986503c65c857f25593fee06780bb019a15e480385f321e23feaa07c18d058211fca0684d5197e06bc65390ab00fa1a32a06cd3d1aa601fca05c00b195e101c2b190f0a2ff33045f380dd019a07b48bf90e71972158c2bc8cc308fe40f48528cb6a813092c6555407862208eaa02c32f27bd500e0798cb0a7bf06c409553d5a7be32ba903c2d101da4f8c654819127f23ac403b9207196e006465f83b9047a13542b18c199832048a874c563059632bc1628cb105a6330c03082ad01a202f487493f30ea21ccc2f285a9198232ec2bf8cb9080a101c20b83b927aa12a27ebc34d02c93d060ce8061062e00247968f3d1e8200341184009800e00247eb5401872e1ce436893c6a7ff06440c98ca5065e32d29fec57919814fee65d92f319714c462178cc09d5b3ac465b80ed00ee3e847568cab197209149e68cb319621cc480f8ed9262232d2756c01b1d594fe600a80b71d8b3b1466053f7883a145c65e53f583260acc39c53f380fe0ae479653f1827e32ca7c5c2b1056e32c47c58caea7df0c949f6c24919594fae1e58eaca7d3091c65983251959428e1e490a2a7cf19b46615317855a0abc15882b5195e32b498b8cc2a26304e465e50e583ea07b415485cf0baa0a8c6578235046e158c0168029004a01ac0798f9b1f9244c465f8cbb091204ac6618ca50b52135487253e5874a32ca9f1c14d19654f861928cb2a28f451c03b43d1891a0f429efd2f727bb0c8c65953db9e5233029ecc245049233046558f2917cd4f5e65e815319654c162319304a7ab118c65b53d39daa32ea9e8c13b027e2f9c20e8cbca79f04ec65953cd8ace0ee423f84068aeb0a6c7bc456f8aea15ba9e5c42917154f26049818aa11f11a48479202a78f03740dc4fa38c363e8a9e2c19109a2048a9d0c07f27412f965f28bdb0ace2eaa9e1c05907e54f060278118a77b015c08c4fa58c3600647d24bc98c322f225eccbd90c324ef25ecc61b0c32137c1078b3696eb2f642628b74a77f124c20a53bd89be27da9ddd0f121de0aa29dcc61906922f329dbc6bd1a7a4ed600783fea767376c6fe824718fd4ec62758648a75f0d9c0d68360a75b072c29253ab82a631229d4c10b02e94e9e07593a5809a01da43fc4df10fd1fc626f87f0a747020c0438f42a7430ae4346539f8106008c00a80850232050c0c3539d89da328a8c0c089010e46023afc60f0c26161a379d2a504aa1d7c379539b84aa4cb29ccc61b272f174c75a40c58ba203141f392bea72b021c04282fb06cd4e4e1a28eeaa723030c06087b907254e3e32a82a69f1f1e0c7c78d20a6ab18c429c9354a71b0bbc15148918ba22242182c02d00560c129c5c5d10ab135868a990c10eba17f46b04d9585520aac6ca872ea71300ac25b930389fe4c0c27c51c3a386454a283c44f0a0e13e29c3c533005609a418190611fd60d9c247817308b54e1604380891fd54e0e134842327030aa407380a2a6ff04e419c537d89ea)) (q (ReplayFast.packedGroup 6 0x32b40028ca5032e03d416182c7195e32d41a683170f0a15f436c4d298b1632e41d28cad0ace001465280f5003a008c0078d291e8a035406086e901a632c418b8487090632d46598cbf19760e7c7e38f8e9e8b0e946568fab000a32941d28cad1a7232cc18b901d196934e62c58d39197134a62c58cb908fe0e946568567000a32940cb807d00e203d4188868d0dd3162c65c8005194a03d400e8023001e03540698487090632fc6948cba874b00a41d286e901820fec65846e9874a1ba4014836d1a4135b624385170a291ba62c58cb9003a008c007847508fe11f46618cbf05a63e6c06980ed240e2f9a1d2c029074a0b449ee823a874b00140b092b90052330437480c119623d541628ead202e0bfc19c8be7074a037465446e9996a33042bc86e90b1632e46618d3988fe34860028ca500fa065c377c0f500e21a32374c58b1972330c23f8005194a065c03e806100e203d418885731962030497b86b1195e1b2c7eb46dd858e34e2367c005194a0074011800f1ffe03cc65a8f87062e32b22c5c48500564c4476e45818dba306a2b9c2c50052501a2b8cf3d06db0c4411f41f98d9e1c5c37781e7062e095c16d836c800b00142b88cc3059232c41698cad049207e22b8c581000a0414653807d0212041c0388b650ae632c416286e91a424f3c5f38cc10b1615c465c458b995a018c23f86b101ba32a42c591309a431ba4002857319620b146568063020a329c2c0807d00e24fa435893cf19662f9c06e90de8dd3041465380050ae632c41638cb5058632bc1a6858101ea15f636581648ae74f646568029020e04245b28cc119660c9411f857d0ae516ee12293db1955160600280d1020a329c00e8023031e06646548cb527c633f41688d6d17cd00160028cb51f1632b49ec8cb10adf407c65940059f1632b40318105194e01f4083807101ea00a41b48199000a09742c086c30ade11d42498495091e1ae465c8cbf19761d0c69083bd069a3fbc226456f800a04240838b650b7615bc66045bb80560014978825d020a329c0cc8f8b195a041c0848f450b021b0c1b480f5005216ec9ea8fd7195d16ee0318b650b4e199c30b85bb0dd14bc6002825d020a329c03e807103323e2c65680630056041c0848f450d721d0c2c086c306d203d40148cbf277e32ec690834d195e4f542d3844d077a4bc29dfcca7277e13ec23053bf80c6169c2de86e98dd232ba7a2cf45197e11f4978d3bf19713d165b293bf19723d1423b8cba8b0300ac0838109000a0414653819900fa01c47c58cad00c6097405a8023003a003c23a80d30b0232fc7cd80ed1962460e1248be69e8b17cc3b6c5b90e7f199c30b458196ca11f465c85812622460a12ec01d0046003c06a8f44800b0414653819906d23e2c656810700e203d400e80230052003c661800501aa034c2428487090632e465f8cbb0ace09743b6873f25e21e1c7f7c5a727aa32ba12ec6c302c50016661825d020a329c03e807103323e2c656806327d21adc3a8802b000a32fc7f7856719724c8c6604fef80e24bc42d393e0800b4fa40158fef197232cc7c58cad0ace018c0828ca700fa01c40cc8f2d0d3a1ccc09d93d1000a2f9a9f4c47f08f64fea12ec63104b94f860828ca703320da47c58cad020e00a49ea8caf03ce0d349f48257196609f409d8be7048e413c655425d99860414653819906d23e2c656806300fa0424083807101ea00a45b286170a724f5465781e7069a4fa412e85a919764fe49f080b4a7f300ac00e8023001e11d423f845d1972125c7ed53e981ea1bb49f0c6c302c94f561b1827a9f174f84014823a80e33e2c156802904763e2c9ea8cc3058201c29ebc1251db642ea9eacf8b055a00a49fe823c9f17007465682bf1986003c2448f8aa64710bc7ed51e18b3a33028e6c2fd239a478297ac47f08f632e465d80890ee14a4e16480d305de1254881520799620b4c660857921ce50228a3ccb5033a32940c990df826e32a2869c6990e56105c2178437197232dc1dc90d30592330c23f85670801434e80f8cb50d3e1b5c80b8ebb072a32a40c981b89d5b110c079800f00ce4fe47f38cc300ee006c8698cad1d5a3f6c65c4eada7c632a46d88cbf032a4f3c65284d51d59434e079844325ea451c1a08cb29fcf0b247a24f01877211fc20c856308021cd435080390dbe32a47808cad0b163eae9ec8cb09e0300e41dc847f0832158c20087350d423c046588f6381be01ca780c41900721b7c7b18ca88dbf0374039458b8ac60fdc2ec93e317ce03cc5b28cad0b160afc1238cb31956407c75d90d3053a0a3c65a80d1195e148c0f384ad026e10dc6528cb7062e134411886df27993b1615d92929b634f5c66080ed090e36c465c93e31952019c0078ec519624fe40698f871ffe0b246568cb51986064c9e78ca509a23ab2762ceb11e5203b42438db11972019c0078cb7077210647628cbb0112034c659931727c632a40708cab027632940c884d11e0211fc66182d3048a32b2780cd3d07fd3b166d88cb9196e106498b93e3195203840408477196604ec652819109a24eda6d8cfe701da4c8a5c5c68f1835001603980050801003e0078cc083f34f3c5f3400f83f22f9c9f18ca9001e32b45b28db119620ac40708b8a9b63110c06780bb019a0bb480b84ad1f624c1a5c5c1f917ce110c0078cad1e02) (ReplayFast.packedGroup 6 0x374035805f000a092c6608cab280207b423a8331006201cc19c8cb700b20e92018c47500d600140188039196e0e9667d9015197611dc65c4331872e0cc219cc4170836161c65c8cbf0afe3fb2198c69f0dae4f1a193c47f056a03041938caf00fe002c65e841d1ee2310465a8325194a13440ce93b6864f43c4005425d8a66157a0b9ccaf03264fca004c25d01da2f9c0b9800884bb05cc6588cc10912003c00582d30af24572114c0f109120e9a0dfc3c3279505ce660848916ca03cc1648173037e12a40fcccb301e6405c61a85d505d906fe2bc8cad1d5a2f9c20b8437196e00e46598ce91952037486986de82e70b240798b65206a405c7fb82ec82cb4f94654407181e63f9a011cbe7004601c4658806b195a32cc06480b916ca091c65582ed053a30ea011c125001e008c1648f9a824b00140128015004e022465d8cc108ee32e42bb842f230901c603593ec80472f9c004ccb10492481c656400596ca00ac2c58cb902ca329c085810d000a11d423f847d08ee330c65f8cbb09ea1db42304005801232fc0028165194e00740118fa91961008e0df800ba7b232b2002c00b037e32b42c58cb9000a329403881250046330c2b38f4103f232d2092c0d1001606fc6568009197e162c65c8005194a03d405580c119621b3c16482c3024a330c65786c50ace2e2a011c00b037e32b40028ca500e203d416a82cf196a32bc0ce83171f29002e0df8cad001232fc2c58cb9000a329400784d1197a008c060800b1962034428b86cf05920b0c28a8cc3195e159c60d91d1064d008e2c58cb9000a32942688cbd001232fc0b28ca7003a008c0b98191033a32a465a90470a3202f40688ecb070205b469d4173837e32b42b88cb502e607e61638faa82e707e40b98331198507e60028ca5037e32b40fc8cb3062215c465a858b1972134465e8165194e0184038800f0d623cd4114825d19620e7c84a8393195e0d2c7b4827d05d5097612483a483f3097419c8cc302e607e22b8c005194a06fc656807101ea0c5c12e8339198605cc3464339800a329403880f50d1a0cc62c58cb9037e32b42b385d9001232fc0b28ca7005601fc04087a3195e32ec24684f508c216fc8ed425d837e32b40048cbf02ca329c2c58cb9005603440fc807f010232bc65d82cf09ea118466185bf0ace476c3d141f9800a1bbc65241bf801232fc2c58cb9000a32940308071001e07e406882cb05a20b141698caf196a32c4661807f033a030435c8743064e06fc654825d09a2145428c8cbc84bb09740028ca503f20b1465880c105a232d40ce90e8837f07e41658caf00fe01c41628cb101820014652806105a232d40ce87390da206fa12ec1f9059632bc03f8071058a32c40608005194a01841688cb5033a1ce4368825d195206fe1cb819d037d0c9e0b28ca70b1632e427a832684bb07e41658caf00fe01c41628cb101820014652806105a232d40ce86b90e860b4c6618009197e0594653858b197209742688cbd0a32090c193c787197509760fc82c5196203040028ca505a232d40ce82cb195e01fc03880f5005215c2121c48d26f907e60048cbf00160594653858b19720014652807101ea00740118029001e411c2438ca901a606440768be703f2134465e85170a2a13d465d80810d6507e60048cbf02ca329c2c58cb9000a329403880f50d7a1abc040841b197632dc27a8eae80170074011800f01aa3dea004c029001232b40fc82d1280e002465681f905a20014652819f0b1632e426a8165194e0434085807101ea00a45b28e490d8e1cd412e8f3d00fe02040058caf1976101c1ae85631a9e090c2df83310c2d0976014832683f300246568029196a07e412e80c119620b14193c6e90ac608f212eccb504ba162c65c80f5000a32940fc8e490d8e1cd478a8009195a067c26a8165194e042c030807100523cf49f9800b195e101c1658563048618cc19c425d8b1632e407a8005194a07e472486c70e6a3c540048cad033e1354030807104ba3cf49f9940a84bb0594653810d16ca030465882c5064e158c37441f9801232b42b98cb101820c440028ca5033e162c65c84d5005208fc874823a801300146528009062e097465a4009a7b232c42c58cb903f2330c2b3857d000a32940cf84d500e203d437480091e79097612e8ca927b232c42c58cb903f2330c2b3857d02ca329c0028ca500e203d41888cb3073e4254657807f0b0203746068be68b03067c26a86bc84bb4f64658858b197207e4661856704ba15f62c58cb9000a329407a82c3058e32bc65a83170b02392212ec005194a097437483170ade32d212ec58b197207e4661856727b232c40028ca509aa01c47a08cb519660e7c7ad41f9a7b232c40028ca5033e162c65c84d500e203d4164825d0d7a05ce0b28ca7005600a403f8081195e32ec24785bd04f605cc23041658b1632e40028ca500e201f40fc8cb10182059465f847d21c105960b28cb50afa4f9a1d2c15317cd05960fc8cb1074a32b40028ca5062e05920fcc57d19860074011800f059207e407980d283f315f42448cc282cb059406083a5195a348400e8023001e11d406980ed230505962be8cc3074a32b40028ca5032e03d416a82cf196a32bc1a681f902c915f61d28cad000a3294694857d196203042dd8d3917ce0c5c36e8cb48afb34a42c58cb9074a))) (q (q (ReplayFast.packedGroup 6 0x41042e485cf1931325e03f8f1e8f3714843cd4c5d80ae0fc2629c305079d0ebe1d7867298771a4c8f3425d8b960972614c2f90f01214642885f4984b084c611c7571e1630669ba8546981b08ec30892ee845f08bc2c44be785ee3272050c5330476174412e914900a20a540504b8b8af24baa5b2c6310a1a17bc3374b0987ce4cea1d7c67d07620ebc8688670801711ec00540e5879e3b72053c0e5014d2bbe1a090f6923f18c433948799f8219ca1ffc72d0d360ffc057807290ef120c22d4785883e3b9479f86de8f0711e42254771830e013c0c2476d80aa01440c4475184aa48a23a0c269270e3bdc7ab46f38b9e3602377c559201614d478746e9809e3fe2051c04f01451b762e382a9091e45ea367c50b250d1ae62e691c88d6f180c7d846b3805a09cc13c82cf10d11abe35786b31852091c6cb46b38496091461246af9b26308c1248d908d1b0d745fc45e58b9e09a415445bf93d224f462e89ea8b770de4926458b8c760b847b345878a62165482f45818c422c242b9c5730c42188c30e867b0cde19c4519887710f21434287838f0712459448f45738c4215c42b98b088afb48f42fb45738be21884311861d0afa28cc43b8879072215ca2becc170a1e21dc43c8573a1ae2bba2b8c6210c3e2c322b7c08900d60b4c81b445f8906119c22f427f81121234867400f801e33fc671827f19e9120632a83ae886706bc0bd440f85f64aa21d3c68320d50e962ea84a883f301ac0fc436d8ba6157a198c5d91c210c9e2e582712286402a121c5cf04d2171a11dc457201d08d62e685d50421028607480a0845f184c305833682e7176c29686f280470b5486a400f801e385c1418dd6801f0a141408dca80170eec85b400981ce0a4486540078b9a4102002c005001e32c415a80091985001600280071976002c65c93111da9001e198847b08f2001a005c33108fe11f4003ccc3004632fa002c00502e632b49ee800b06622f9c3bc8cab0496500a002c00b280600141988be7049609240038cab03da32b2003c00b017a0cc45f38249047632b2002ccb50016500c117800706220014652800b06622f9c0788ca9072e3d82117c005194a067400580d506622f9c02f87390da20014652819d00160cc45f380f101e632a46588397278d07e60f690a282e73eac007c0f3001500169f88005001e04ac005833117ce03c4079815f27de32c20b2c4171da900c6241848080170594018800a818314741214031998200c47c68cb880630cc45f380c102ca00c4620940880630cc45f380c102e60b4c66182cb195e0b4465a8165006232a41258cab1966054419340c182e60b4c66182cb195e01fc1688cb5055a03440b2823503f232ec2408cb7077203020fcccc3195e01fc1de80c18ac611fc060833117ce017c1258cab1966429465b841b1e02100465e8733027e3cb40ce8ca482e701ac0b280c106622f9c02f800f1e4e32ec0408173197211dc1de824b198200246558cb31986439c7b88c77064a0ad42b18cb5194a0674796873308021e0c20b841d197e32f49fb822e82e701ac007848501a6009c660857f085e10420b2ccb1001e33040b2848503f232b40b9806d0e5e32bc0f3842f095a00246618d0d06da0bac966827d074a1b6479a8ec527a50e9660d8311196639441a441f9858a15fc8ae41739982059424280091986003c036872f195e0aec686836d074a11942368cbb196e11ec2d483bb089a1d043a885e482cb0db46608b6519720e9c0048cc302e60594254840f03f211fc1988be7058632bc1d2846508da32ec65b85a9083611347c48400881f0ef41dc8cbb090232da0b2c437196e0ee41988be7086e32dc01c841708fe100439a86a102c90a762548fb1095905ce2078cc1074e32e41988be7086632ec2408cb7083632e466083a7086632ec2408cb707720024661847f06da0cc45f3805f08021ccc2b7829d05de32d465482c301ba05ca240c4370f390a7665c8009198611fc66083a706da0cc45f38b65048e15bc1758cab196632d414e8523095a10fc21b8137197a32dc65284d107720c5c0ce8c18886732e40048cc308fe0e9c1b6833117ce0ef421980dd19521204200872d1e6a0bbc17582c304fa32bc0f38ec489030cc45f38417083a12b42908cbc886702040048cc3057e32e423f833117ce017c2b782ef05d632cc161827d228e32bc35b85a903ce3d1a207cf5919590e9e65c80d105da03441988be7001e0e9c1778293053a32bc6558247195a32cc75d839f195232d40188c5321ca3d521d3c0d105de0e965b28c3519650db61b68cad0ac633041d286c11986159c65c931120f63434759902f05d50e961b68cad0ac633041d2900705da330c163856719724c4464d85a282cb1b7c0b243a586da32b417285631982003c0048cc30ace32e42428771085e009c207436d8ac6330416290ef21e2314c80b82ed0552174c2cf91e1087e3c12198c33119810ce6219857f2132104a198c3311d5a32c2198c331088603b49924331a62e03040048cc308864f3c65293e3195236c465f8481032232e47ef84d50032013469e8cb7279a0ee465684070ac60db4a06412581e63e1a018ccb3006232c416282b900fe4ffc06e831100d6003c1928ca5024a354c9d090ab010a3ea43b88c96824b03cc162800f08ea4bd47c38125198500c615c807f27fe) (ReplayFast.packedGroup 6 0x45dc33d800b021e0674878865504360a9c1108543055a0c4420b8339023a34fc6a28cff024211dc6a3411d833a03dc08e86c50e2e0dbc2638e39072e395c0a68db6867349f47438e811a960ee407b80431b060472087ce791a6a131c739400b9d6241ac62081ed251a345408d833900160d340f6906b18824a3493e804b047a18cc33b822101a203340618fa300ce312c80583d5206a153473a400b869a07b483590f118824a3493e804b047a345408d86330cee088470880d1019a030c7d1806700160f440a68c4b021e0f54188900b206a15344378e1f1d0636e407a900687a307b48358c41251a345408d8eb10673110c83f400b9a2a0d340f6906b07f63104946811b1d62002c83f83391c4d002e1a6906b188207b4946927d0c6619dc878804b047a088470880c307f6345408d8fa300ce0534625810f001610c46d3400b869a07b483583fb21e23ac42b08f150015043e1e886170a6a21bc617810e8ac307b48358c4106220fec68a877b07aa34aa005c73d0862384c719800b1c750f568358c41009607b411e80bd01a24a3468a811b1d623e8c76492ad20fd0d360f6906b07f643c4620928d24fa45dc32a804b047a02f468a863304360a9c758867b0cee35fc11080d1019a030c188806707ee402c80f8561069a3efc3c3819d023a03d407b886f005e345c27a83d48f0f34cc6c7877b1b6605fc0ef434d9d6234540f6906b07f643c411e928d18820c44025822124fa45dc32a867b04360a9c2b08543082e1afc393834d1cde34cc1dc804307bd0d3636287170d7e1cec7588d1503da41ac1fd90f1047a4a3462083110096088493e86330cee45dc32a867b04360a9c03380c3019a03448058561203e0ab40ce836f06e2280c70a834d0f0e13d47214a039a2a41ac6208633009607b4110928d02363ac403783971cfa280c83f4e7d80963e8c0a68c4b1fc636ea2b0c4d108fe030c20b81211e5233fc7c48e7c8243134420b80671ffa1cc476c812101ea110c2b0500781c211ec8034d838d7e1c9c1ef4d7f83da41ac93e8c5f188133c603f807b010233c268aceb103da110c68a901503da012c0338c41047a049c11080c310de4c0268ac4431d6207b48358c41251a34540a3907e9a2b110c8358c4103da4a34758907f02a635fc68a84c71b0541fe95a9300a0d7110c80e505f8cee402e8058514a06f19ec50a50358c2e407e25c901ea05f07440c2501f896e00ba80eceb103da405602582210a624c02805c67b0ce1402603080651ad53fee0cb8ffa824711fc0948122a00f06749d04ffb89a24f5a256d01701a212b2081c10318293fe633d8c1725a614927fbcc15277a157a6bac61f1ae93fbe0288220856f02ec05e8509119e19d20f3c1e7056e09622a0c5cf0a82099c2e14fe784d23d0a7ebc595181d229e24788a69f8f12e40874c6b810e31aa7e0c4cf19250d6e0d6835b27513ec605e80d121113eae1bc83609acb138c4b8406380c2018c6b24f95809a0fca7c7c47f20793e3633890d10ce512b607984ac9f1334e47c490ba9f1719f48cd4f539ea609427bdc2691c213c3e04f85d51e1d3dc68f491b69ecf083c5f34f618c66142460b4f5b84ce07fa7acc38f14293d5e0728590873705841cd4f4798720f9c2d14eff86d63bfc9984179835e05e27a2d29f202d3d0631187d09e7b179c8204f359d624bea78fc61f0c7522862ca91d6873722841cd4f1987ce0972781c34902b13c06247845a9daf069c43c4ed386d622ea2b0c5610ab13ab6009801d00ce3ab22b0c86f04321582759d1c7241d3a3674686d49b1718dc1a4434d9b160d3470a4ead8232056a746cf151925392677493bc86a30dac1a84dcb8c260bfc9074db1857a0ae46f04da9a2c213e26cbc60f0c1218540fb4107820e4f7a65bc18f196d327629c8c9c93eb3e744fa4d91831e4aca3c2c0390f09354e23e8ffa9a8706440914d3d88a64e2262dc24b18b534ee03f934a997f00a465f4cbd8c2232f21d4c54307510dde2a183769977033465d4d3988ee4702655c0f3195534a63418f189a4303cc804454f8a72468a0f9c1f30a9d343606b930a99ff120c83f4cf5899a461a674c06b23552d9633d8b6499c7172c8054ccf80f6333a661cd430b49190e0f7864299830e2c9684cbf802e3b5a65ec4b7250932ee1c0923a82e3144c0b84cb980aa3c0a65bc0d90375324e0cb931c81230a04048479d89061e7263bc1ad216530be27a8ed2944718346174a039e5231ea4ffc2d1048127ee16b85f893eb3a7c10849ed8cfa288a4f2c1d307690ebe33e83ae93b70b4c63b49d18df20a3239bc73713e926ae11b81fe8e6f26ac39b49c38c9a04aa4d5c50913d91fee85e863a8e6f19ec3fd873709d6280a39bc7fb09b61cdc4d586330cde17644f2862113851cde3fd87370bb2188c26d89c3992618e239bc6370ff6136c33791590c1627944ff91570f221cdc27489d11d1a0f5c1ee89db13f61ff62d1938a8ff714943fd81db13851fee65b8525264e1fec3fe8cbb197242045014cb98ffa1fec9938525197619bc30e8da9197132ee24480229973418c2924cb79dfa19cc33a8a030c3a17644284cb5871e45da659c509210132c699384a8995f084c8dd4cad8ba2114c1f28472995712242564ca98a2613f427c81ad0c1a19da653cca501a6144c9944ca58a2217ac7074c9d8bce)) (q (ReplayFast.packedGroup 6 0xbb43e180a5102609d416e92b10fd61dbc4088595001d008603484e922bd007603480c70172007427481db09a61274284831306f205ec010861b1d6e174c8a587bd222a1e92010c4e909a60c4c0348d15073e032c010850903b6127422d8417072a01ac0338013003e088462486af0b3a158c03681bd0daa1ccc9868c451b8637a41258c56837b070405581bc80db01b4035806711c64654634824518850c4e27484d30a1201a40ed80cb018e18f43f791070fba402c3018eb7053e458c18947ef80d21a0c3f0c1db07651f7616b85d909d2134c28487dc8c7b134c28480690d06076c1d982d7220e18f433885d90fbb334c44a463d80d2183c3018fab05263ef2269c0691a520c4a18bc4eb19fd0c4e034801d002604648af42e98bb647f2034c01f0026211c18b806904420c4c1a280c9017201ac03382ef0b3a3122034c3170c6620c417080690e063c2c349871d07320da40f5867b23ce19c2034c2e91086134c427806889a7211c18b83450ffe0bdc6a6882e80d320c44218847062e0d1417487ff019202e4177806b00d2019c184830b2406080408887e102ae174c0db91a50e3a1c3431e833f06d2353441784d3069d18f6309863d0abd0ba642182e906260c5c418806b00d2019c3f787f905c2200c42a878b0f261c8c8d28399036e0da419f86131e160c2c3ee81110876055a3eec309240608041b687dc90ab18ec31088828fdf20c430f8a0a8fd7187c6a242e985d21fbc10087ea8fdf211c18b834510862c2443947eb908e0c5c1a282e9062622e43ff8013003e086c3f58527111218942588d4d1f8a20ba3f5c5d3062e0ba442383451086156431ec3e710e50ba618b806b00d221541b4833f05e6184c3f582e904020c2438287931e3e18f2174c06b00ce31249a782e88c7b0c4c06480b900d6019c441862109be18f43c58f0b06120bbc1008c488fd7210c18b806b00d221541b4833f05e60c4c3fc87ef0962017439b8ce307ce1faa42ac831062621543fc8f1f0f261c8c699839890ab20c4170883107321c747858831062e032405c806b00ce0bbc6388ded1006091c184431390860c5c31a83130b2a464a189c847062e0c4c1a2883110aa22cc17086910c42220242ac83105c2211c18b8313068a20c442a87ff041e0e64611871c90ab20c4189935323ca1fba189c83105c201ac18b863500da01a41b493650c2616442ec8847068a0c4c3ff88550fdd0c4e03583170c6a01b4034836926ca184c2c885d9108e210c1898595068a30bc42d88bf26a622ba42dc5f70eea1d5c6da88b31102215631087fa9087211c18b8345000620c4036806b1df61fa4421820f10aa216c31a85310b220b842ec8aaf0ff5216e4238317068a3bec3f488430b46000c1078855040e1f342e98201106201ac034806718b64d3c8eb86130c16216c19f861f23d5210e42383170fd20d1477d8003108621ec42d8f1f0f163c2c7a48d4d103521ee00186352326217e9a98854908720c442383170fd20d1477d80030b460b8431a880306121c143c98aaf0c75200e035806905e617f495343179006000c695885f0006201c18b862b0cf24ec442143178fd2000c4188013003e212c18b82010442416c43d870310b61b8c1708e8e862f211c32380031062032405c806d00d601a417782e1062e083c42a887b1a6a216a18bc06b00d2355c7ec83171b7935162ed87fa99470bd47a04c6d85ea448a401cd33100521b604f85d5055520262e98e50900720244018847019202e4036806b00d20bbc1a484ed1086499c24e8c6d10da08b46ac84d11bcd31b603580670026007c6368deb048e37548d38e46901334ac6a280c9017222241778ca30fde01ac009801f0b2e16644048881044246ba6a2c4ed111134fe05580729a6b08b46ac8de709a237aa699c2e11061203633d92369007200c1a488469007203493388110fca20c44019241101e083c29492650a8d34ae6c588469a2b13a467fc06900ce33fa423c847109e01a4033815d1d5a07440f54cff9a560572427c4e903d5211e68a83d9022233fc77d8003019201ac0348067003a004c00f87e90232057426d884f108e212c3108e01225a206c17982f502de201c90a83671446027c97782749a2b01a40358d15066a0da40db883119fe3bec001884b1a2e419268ac1b719fe3bec0018831100e345c3f48e970f261c8c791839d04020b5c68a4d2b83a23ab268bc4e309be212a68ac06b00ce30fa67fcec109d6210a669c6230ff5312e25891dc907f176c2fa4831906220fa617c06d00d6280e29c88358bce476a418c831093a20d23c3c6b90c2241a23b9c1d323a51d7e02b921c8e2f173c134906f06ca182430986590cc641822b0d0312332425a2a6c62915ad13c696483ae888b184c30786150b1a490c3af440f8b4a1632202c2cd1b2d0fee0868e6087ab493c3b985f687a314dc0f6855a872f137c4be436fa6ee4de21a6c0851aa9012e70783928017012c0058e7a824713440914339833e1354a088d52823f03fc27a811e833b01ec0408cd28253185c090c4f1091a4a42005c4430015047e207836102f50476094811e8017002c0a38d1502363ac40f6901d18824a3483f410f88fe1012005cd1502363ac40f6906b188208f494680bd001611140a9907e80170f5468a81ed00963ac483583fb18824a3493e823d0186) (q (ReplayFast.packedGroup 6 0x49fa44ec00322c9125e0018496912b000c90c489180062242444c0032285220e001914c8e5f000c3974881800642ca43dc003217d21ce0018cfc90c3000c456485f8006411a42cc0031da1214e0018ffe909f000c7d4484780063e6a069c00301a520be0018e9a805f000c01747a58ece1d823b7c76f1522032401088fb0cf218644188a888edf1d7c487875f019219e430c802112123a7c48688c711b614243b782df1dfa3ecc1b48fd911cd1d7e064863d0c32008433c89f515890fc628487a4819320bc487882f158a2b8c0108ad902de396406483a9013e37740c340c981924bbc3af84b707e120be010882f0c7a211c485884f0cf612c448689151226142426f852b1f66239c58b88da909f173433d86590c0e2434425c50920d1211e484863d800620bc33d80210c7a20c430486031b9249748ad48319d3e3e741d4463d80422b0c284889f02de49ac648863d191520be488867b00422b1c56d850902e2227c0b7926b269a322c33786151d420b3c77a476b8a124bb463e84fc8c033b542c845dda0ce0f622bec7751d2903262e684572425008600180c9004220c4973876b108e20bc315857d15c6214c4b88ae50bba0ebc295825506d20dfc50e82f9159e0d3c25886290c0117761a185dc908f4434427483190622a3c4188021019219e430c8e9f15c625c416f884706d2326c2ec91fd139a30943ba484787321c7461289cc906300843b5881f8c5613ac35745dd90622872283d02509f90e9e001807100250326010876b158a19e4275885a804315f43b583a7103e008406485070a122b9a283c50715cd15362ea8ede8a0f000c8818a2505f219f443084a10a0e2154575852909324b24994829d0cea18344b985d925da41a40b090fd15d903265738915000614244308847152a28941b580c912e61774576854d09622b5a2eec50908ae16e483484fd0476183484a8c168a9b14ac12a854c819319ec2848e9f1d42180c06444bd87320ac612982d7228900861d3802126a62732010c003074e1dac40f85090cf6443401084a109320ac499492c90eea1ddc306861d0cea1d9c3c6906909f2176431c844908d63812158c003094219ec24c85f525921efa010c76b0afa19ec284802109b6137c35785250c6606dc9518ed3143100863b5857d103e0e9c0108003221a142430e86230c420f6460b82d510962862010c5090c721e2c3c8869310be12f4010880f05f218e43c987230f121c1c3c886930f161c3433d8a9310b21e8c749835106d6357c18d825302c236b41cc80e105624bb4606871305be17d475085dd1335217e001910d0a1218cc1ec8c1705aa212a25ec509101e288429484bd0f020bdc4d0481f958a1dac40f867d10b6136c2849103074e15f45658a170c46008431c8ac90f221a4c407485b8a121abc65888578c1a4ba240fcac50ed614241d3857d1596242454489c7103e285c31986af182e136c1b4863f1eba459c3c58111036e1c345d68184903f19ec311836b0c7622ec3c881b70d26149440784db00422b221d3c76b158e207c57188570a12141c48881d7074e34a47de847124bd2156001863116ca4ca240fcae3000615f44e7876b158e215c2848911103e211e3198c17071e212a40fcae91522287c1b5862305ee1f443c788bb022205840db81848afb211c40f876b0afa2984533884f800614244798efd0706435a2bec8470ed629845338a590c3219e42848cb31dfa17641b48e9f12a60b7c2be484b8722435a2beca590afa0e62283c0030c06181c284850709424b2460b43a7800612841d384992591211e5348a6b26a626c2421c27b26660b34338481b8a724b0a3b5c81b0ed618ac41cd07d15b120c64e6925915c920be2ea8d8090371dac5618a6510262b6c54689cb12de084c16f881b2002286a40dc64d15b1205e2e68f3c90271864408c6791d3d1dae4088ae08a9b0be41a7870f0a9a1daa408cadb26a6272a25fc5d5013e0aa225ec4bf097a473c751915689e3000c1d7838309e228ec4f2480fa5b23862403d3550a9e3ae464e48038c1a4a44090900c8b9314e42f385c88fff12c46b747f981d212a23f7c269238a090a3f4c7e906ba4bba3f4c5cd08ae19b42e247e5a0d24d3430887cc8fbb326c2da83648f9b115c11d931909f91f0e2d190748f7b495c57447ab8006407c972802e8b731424308860b09f216e41ec47a5992240ec2db8c8c8edf236c10989108b07000c2c146af800614248868ff907b118f625b88a707b115a626f89c889a7179c63c43d98a124282198c38b0bda19c218bc25306610c4e44e920a83d7179c8ac41c18b9a3aac83441bd86fe1082077c50912a1032e2e7865881934a1c43c40c78c62247c33783690bb20d3c2ff85ac817314e42f385c30caa4562036c32325ed01ae0778d5080d308dc6bc4003800601a41a381eb062e000a033c52d0ad1008629491570f161d5c61484bf239d007e17a81110fa1004e3418f328007004c77d801f0026345c03481db0006212c41c878b1e1600841ec8c8f02221fa41d38f4d10360dcc18582f5100d008641c878b1e16000c034868306821fa440391f70f9a44a442f401fa31a004e00981ea803b173c2e1401380d2004c1a08013231601a2009c01d102e1eac009880f102e1f94010820f23e5004e0348683019202e4009801f0c3619642e985d10b96) (ReplayFast.packedGroup 6 0x23fc46288fb11b20bd427049078c363ef2482ce0311f91d1602e8745120922962848e188e8b188c31d878b2182132460188d88c7301744814377a49e241a02ec8a506ee35e445281d106ee257c31192a30c721e2c02e8a99233e26bc54b8623192a12c43c0852d153d017631186390f121d143c886930ec61e2c7858111223a26e44da89bb00ba203c4e0495f8c4618dc552863b02221e2c3c88f0b0ec644744db8e03249e270226cc61b0ba63ef21bbc8a503a20ddc31b8aa50c464a8c31c878b0eae13648458c2889b32a748aa8a8886ef0444311863b0f163c2c26c911d12be26fc26f84b10a560ddc4d7878089b3188c7858767223a26fc4dc89b709be1362614cf0b1aa92a960e884e91e06425c0c24a8f8ba2475499d48a59a6a188c31b86390f163c2c4528c2909de2a3c4b191f713792a3e55286230c722a3c54d87890e8a1e443b18637013e017455a85311aba395c8458189039a425c03b92889caf044468d89bc985322943118d350c721e2455284b11536380c55a852d21fe26f2452c6231a6a18e43c587670eae2a9455984b10a56454c87d8a9b18520f5c1008a5f114a0dda722d1bf0e6d007e00f873692bf26e44af9253154d26be17a89ae92b738ec8fb895a932f47dc4cb4e43841e416a71dc62320b61a44122865c9c73422c71bc86d00d612fa719c5a31ccd387e21f85a4901f14244074e1585523b1c1554e018c1a305a6aacd5512ca47dc4df4d55a1f632fe107820b127127ee4fd886c935f0be44d746f18e6a1bc22b6c41b18fd0176258862300b913668e5852b23860c5610083d711490176296805d07fa15b418a84d8929328dc1868948856335d415887ea98af035c700422f858a08ba1c3c38718ad311633d8c4495db0de4576409181ae0242448c35911210d6e307835a80d314f40344405805632fa1c8c67b07210d6629a8d54833b01f40ce432b86b21012083c32b020d1b7636e85c29c2719fc9d84cc1819a3302700c03f1f9d140e0cd85028ddf17443774327810e0c9a6f4c0e127e91d3e23e874e9b974eac9954dc38b9e4e0a6dec5cb1ee535966b289929227488c48940678c4a019a452c4bf114a47624adc36b12b536e633d887a9b6f18343af435b8c2a0d6c976487b8f261c8c3c8869305be4d5c8fe438d871a0e2c43d4db39dae305a6d6c37917cd14ee0eb92b101fe061a1fdc61702020fea1f0c53b08120f8425b9336992b19ec5b286310a1232543b5816910f136a63188a609a5702ec6954da78c62369a178c29b05e1331666286169b4f17c42c44d978c621aba6c7ce850765362e24d84a311b621542879037105d360e2438489009535fe3108623146d28d626f8a34888b18242224a398c3e18843118a389abf182c6af435b8a120d6c60b4177835e05da6bcc61b0ba23ef2573cae702d2142443c4d6f828a052c1d84d5f8c2214246d483d89aab0f949c54d539c223fac2f5845a847b43c411e41dd922207741d94d5180a201540c54d4d9166062a6a5c53123220f0c9004c8b822a322a50fc5d3143d351e05e904a847b08f416282a49a8b0b147dc432d86420cb40ad442b8856002c8c84d3589be2a921c8c6330722143c3394cb9997239c210fc02d0036087a699c017014934ae0e281692295345e0e283b09a2b05640ae80491cf50cde7cf83369a030e3c0694385870a0e1c069432f86460cbc0ad4cff854a3fbc1534cfd890a039267dc1b501a5334e5628c9e9973418c8cf4cb3a206125462f41bd868206f2658c1d90045329e1b983b086771494285882e845f18d416382c9045d0bfe17f833a947719ec51d4c9f8cf613a4622882e991f0e247384c8d846e4aba645c16d1f8d31f624a897298f317c42f780d298470dfc6114c778e0e197263ac09f030d31ae3418f4a8bd31a0c884448b8bd245f424590408c0318048204c5b83f609e262bc2fb035e0d8a622c50f275930be12a8736984718cc1a083ae97cf4cd43384a3b947619ba5d6c631139a185a5c6cc750efe340258bc6310bce19da584c1671221288633e83a114412bb61bf939111b52ba628785f30ce92b9e94d817b0a1e305a571c673244219c256dc17b030d2b66286850f07022272567d05b223a0804565c11115292b261098be6958f09542ed92291c8a47f2562c38f206d2abe3158a3b2101205e22b8816952b422c8ba886c95273aa4112867695231bfc535cb390e6d27b604f926e921f0b4c33b47dd9f5a0a923b7c30501c91d7e30886151ead18f64308f9701a516ee0d692268193176417087fa804300843af890e804300843b7837901923bf464d85bb0c561864911867d0626143c31e8cc101a607741d9891102ee27b43ee8d808607183c7d54177998a05dc1818c9e94d334a42878846862714241894003800631aa1a6c00306992986001903494b3000c80f4a3b80063fe2512c003197128860018f8c943f000c7594a1d8006372a505c00325a527960018c76939f000c65343af80060eba193c003064d09fe001827e939b000c5c649b180063c9a4d0c003214501c600180709337000c94940238006008a4b9c0031f85254e001924a90df000c437495180064ca248ac0032689244e00190b89223000c51d48db80064b22463c003259d22fe0018f249173000c91248b3800638da457c00319f50dd60018374915b000c86b48a78006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf648bc4da98b2a39a24e8c9d10e05366e7868f1e8e7f376463d824b1c5106c60d885a28dbb09a436e410b88ae1ae411d8267005e296427f906902161cfa6c7cdc300a61792606cc39086e0972460c8c118711f7600f87dd1872265c0d847dd803e30e412e84370c6e303400f4233a1e208cc3ee4d558aee3ae46644d4785c21faa64ed2c51a8e09ea623c5a30ab92c5e2e88a0c86a70d4c52f47999dc2024c9e4866f1d764e3a0fec2ab054619540fe8842819330e42e582eb15fe1e6430f90f1153603242e1480795ee14a457a41ff90de07fc530453990de2982061c0b701860bbc9d141298a7232740948b1684f309cc13c440b99861764623426d810e020c05b80c3271902e630885e7100e02e42d28c9904e6102c8ed826d0caa3ae47d34c95888e325205cc0b90242172266ad3850bd526e601085a5137132560108411126131de24484870ce9315647191df18a925a61708968836314cc2e586310bce06c43004301850e0c042344c5989de168c7234c479b82496a137c26f01a51aae1f28a8e8ccf3bc406945a99c461834335866709fe39dc74585a902fa06041608dbb1a22036435545eb8bda17ac0694959a45a2562619d10b03ae19f46c584a30936268c5768c6b0cea17b417642f180a20bc2205c6310bce07ac338840b1f9530a6286860b0cd631ac0049091003630ca0fdc1fb1085285633e838114290c7631182f9063925a616e896883633844664859525ee06c2205c5e70a72102c2468c9d23b5273620489cc983b0b94417466188ae4bbc27e86110cc21ae2313cf4704b918963138a3d0c4a2952313c6270c522c7a538c0ef14e21aba606c5a318711e6612e8799087a253a601c2dd0ff52f4e1c1817495d319f406680cf07062ba255dc67b0bce4d840f5880d04c62aea5c5c49f18b928361e4855e8f7b28343de4b1b891e19ba582c5c70b8217b48634ae79aa60f147f54abb8a1e0e4a112cea9044a19c2553c60b0cb617023d5c60d257a182c7de850909f21eac2db81fe84e709cc77680cd01a217b482f4a978b6a2a5a552c5c30b8a14fc22d4aa18a264a1a1e4c3c90e312a7e2478506953b188430f8b1a94e3183481392ec86a30d445388e9294eb137c53a4a97a62a19c23e6c5090b72212c3e68e00951317347de4a7184a605846064a378d9e034a517cbd50a2e119427c4a2da4f2366a513cf1d08e5285e0b784b708b213fa359c53f0d66274a509d381054928361ee8b04915321fc454446b88d6478c2d549d388aa403a4e6c40b0a7230ca0fbc2a30556173c0fb49c18a4a03cc24384a88b533a242d48e22926324c495d44938926383a4dccfdb2575268e46d8d8e932f4bdc5c58e1092f33b542bb8cc892cf170c2e280890b05256e7aa90ad0765253e62c91bd188e09246ea494981ae037466a42839b7e339c1418de08b5316a4745494797aa22b42eb428f851e3b3a498cbd3183924760799022920b3fb4866908091e30b242f948eb8c661aba473c4df154d230e1c88633118614241ec8507091e11743b588d3805605d2461c3891ec10dde31983d8862b0e4456288ac84d70bec69e88a680bb27344a9401f803e4b6c00f831500ba09ac6bc88e8862b01741358d7900ba09ac00f8a0d145213644a382df0fd63254517405d80ba007c4d4826b146e188431d878b0f223c2c3498a4111e207445168315129e3a545094315813e422c0c3811102de2822158c30d1185017600f82b100ba1e2c3ab932121f50ac6158826b003e0c541bb862111d50dde00f826b05620c5486083dd093a239a18ac1d1062a027c845861d0c42061c08a890502de28ca158c26b003e23a40e88a27145218849a08a1709d203ba135c8d306ee007c31b891d11de09ac5088e0314960ac43f582df129924764698377003e18fc3c58f0b11de24c4108891d003e0ddc4698931134e081c4a64931947e23bc04f80c5195a24c410c8217255600ba498c8ef0c7e1e4434989fa923b269c7a48a0691a7007c5249353134d0dde00f8a2a80bb18ec31089491345007e00f89311af2017439b82f50c461f44088801f15420ddc48e81d115f2467c538401f91a6017400f87370c4618ec3c58f0b0f121c1c4ad91f712cd234e02e801f0e6e188c31d878b1e1608448fb88d2926326e400f805d0e6e24c44e086230c761e2c7858997061a0ea44bc493192620c3446949c18c4618ec3c58f0b0f121c1c4ad49b980ba2aec02e801f12ce0c3439b401f937227046bc805d003e24b24e0c05d003e24c4311863b0f163c2c72187369373007c02e891c936f331c155401f80ba188c00f863b0f161e4c7858723136e2b3c39b49b780ba26dc00f86230c761e2c7858e45205e1c340b0835114e205bc57c49b780ba2c0200fc05d0c462adc0e889b7003e422a4dbc05d154126d66638c4e862b18ec3c587670eae0c524d7c111040238e218ac52b21820c5487d495f98ee1e2203ac0331855016e03a805a920b19ec57348fb8a6236a2462d05708d6414415d905480bb017446288fb11fe40822b4c4e30ad123fe26f84e3093a272247dc8c500ba137c4e948c58c4618ec3c58f0b223a131402e48c18c6e168a3a2c7910d263a5202ed23900b918e63f58afe86ef188c31d878b1e161e24383837689c33a54460437786d638ea02ec7450c720174311863b0f221d8c1bb890509b2) (ReplayFast.packedGroup 6 0x6c657e8129a6a6275a064c2d50765029e182904480b7016c298806b06da029c2e988a10362186c31b80c9044a174c450853106da396c774861b1b823cf41e288af25aa01342f3863509de180431a832d065e04a2112ce5b0c6a385402983ad07de284c15283c301260bbc36082390b2107fe26f92608193016c298806b06da174c4508ee9036218d430d82fb2036014c2f280c905f618d4298861b1419032664787dc80d703240d8805b0c6a14c403581ff04be36a42c388a10caa08f4112875f0bd243d443f425f83fe016c31b8d7709b6365c42e41ff80d606c402d80c90c6a14c40ff8da90b2a161c4508655047a08943af85e9010a020c88d8187242a050c733423d85f608449ca8233a1d6327a0ffc05b00d606c405380c90c6a14c40ff855f0caa18fc3c886930466097c407823c84bf18fc3c58f0b04bd08ce17d8c8f23e243ac578827483ff016c05381b1019218d4298861b1dd218fc3c58f0b03fe08cc12fc9d72472258c9408a5e846718fc31a867b046608f654c887b12e908ce31f87910d26203a0ffc2fb191e0f22064c06b0fba06c2035c05b0b96228461c81b10c6a14c44bc85e710360bec1c4899b1c95016e47180c90ba6230411e80a70362099402d80a703fe01ac11e8d3505c218e458041ff91820fa41f180a7047a238c06485d303624e1429988a704663d6c444812719162bca035c8e30192174c460823d014e06c4132806b00b708cc1b685370c2618442e9825d04da18cc02d886f11d644a408a812705fe0cfc1c792950cc60a943cc82ee80d723041f483e30362029c13280c90ba6238c11e863f04e609b44538633046601ac29b886f024e0cfc1c7929505520a9404982ee80d708f457981b10c66186c46083e907c6029c13280c90ba6238c11e863f04e609b44538481123a08cc3c987230f161c34202853903fe097c129894f24f60b5c177806b05224f240c3813102c20cfc1b4839906a509ce1f483e30c661e2c38685d30c364e1429988a70c2e08cc7ad8a5911122b9c4eb8a77024e094c8d98fe084cb238c06488c103624e541c491f104ca0fa402d40c9814e08f4064825d04e62142064c23d0192219c1cb827396022bfc16e87ea819306c431988c107d20f8c11e88e30c364e1429988a70c2e032421d8ae70e7e4324139473fa70a0e24603443b991e0e5c53a89d715fe366c94040c9918214cc05382eb187210ec2e58481047a032439f48eb8c36101495e85389183230411e86371aee219e31f87910d2630ca428cb0115fe351c4b1483f9dc2000a11ec9c1036208f426d88eb0cf620fc2ec9177071e219c64f483f95ee187c428423d8cba06c431f87910d2608f441f4adb8cf640cc33749c18cf644a40d8865d014e08f44e0863f0f221a4c41fcaf9107e2bda4e0ce052546260416f87eb15ed08f61bb8f61071e40ca02dc099022e016a119c2330479197612e8c390c6e1972443c6210c3e221a4d5c633059f0bec1c4917717ce0b3c1b047dd8fba2462471c9190362238c3ee499b8b82048433b48e39232097461c81b1118210ec31986af122d1f5e4718c55188517a61f1861b114e0fec444426584ca22e44e0853506d9029e0d881bd014e2462240c55f087a156a053c1b106fe029c3eb81b10902230c4338d8a89031a0c3eb81b1090217a248ec36d08764d3a3eec8c3122d17a660681b0814f029c31b8d770c3646b40d8837f123a3032053c1b1037a029a2b0cd330a750f1e0eb914a814f029c3eb81b1078e14c42b085d305ce0b941b6904b0552021c72d827b18be440c1c3899a8ac3029c0d890f318450f1e05387d7036218dc1e385d305ca2b6c2d182a927764d3c70486130c160dcc8168561067d12063198c5f05924cd21e3c7d7014e06c47c288f118bd0eb631a8e5b07de0f1c1e18faf1a9e4ccc2c840a7814e06f40d840a7836217a429887d70c36029c2e982a505560db40298e5b07de32741e38fae814f06c43eb85e9188e18d43ee867d06fe317c11283ad0902029c8eb8579066a04e467088c88ebf0bf44d542778c6a12bc13b8ea918b603443af4c478c6a0bec1b9908d205a12bc2b0936498672c0441f8afe95b7168c7798053256d17a63ee86370bd213bc719453b83ae14ec56d45e983620d042f44c0d83b60d041d64c0784e227024cbc68306fe317c659839103ba17aa42dc5cb180d0ebe1bf8633075d1f761a081b1836228ac0d88a290fba265c00f86830c6e44a442d49c187d20f8c45c48358a66355441a49978362241c515465d886e168a0d8c65d0362186c2e98edf003d15962e98564836318dc61c8997181a06c232ec9c115e61f746e1801f188e188c31d91130f161e2416b8f0b0e0e31ac1b4865d048a416a4e0cc470c4644644bb86370fba370c00f885b90b6142461943039d6a0c0c4e04dc38c6e370c62386230c761e2c78591f712ed370e61c899704ba172c30d8eb506920bac7588c3e988f370c00f8c472732275a623c9d71b86007c3ee8c47186614244ea4303a216075c7c58c9f229e0b0c1814c478fba18dc4ea885ba2161a0c695885b1abe24740098c6b02960e04958863d1ef22d9462349c183ae1a0c1bc8f8b138235bc958800901ce3eac176860f229d370e4eb89078b96241a3eec8e91232188c31d878b1e16237417a87dd0c36480c9cb88c89b832d942f386311e7a)) (q (ReplayFast.packedGroup 6 0xac42c781112562152c14d83dd04ca13a401042b18e6e421c2e7935b13b109be0168da484cb075c8858d2918d603bc7c58ad8842b17ac92a41dd83ba22e2102c3c70ac205ea059c1ef1085027610e8018812f0994059801f040a027413786230c760c3479b878b0f2208043ab8693012e134c2e68457042a3cf41eb91cf11a109be04e80b3061a007c2d3820504ca09bc15888f70c4618ec3c487070f161c340f3c36b06363a4c18e88bb0d22079c07086ed0dae2fca158c0b3120109be311863b0f161c343e6890306a223e210ac4570b9a452495f80e90bea17643c38ca90b8a1444137409d813a081431180b30c761e443498265003e236446f82b709c1027610286230166007c13288d911ae18ec3c5870d06a2237a04bc5cd04d2179404e809706a6020c44a8913275e0e342f584510b89081647680b304ca007c3e688ee83bb09c448940b38a2a14e40ee82b1080a09f41a5852b11de188c17a863b1d4a43043c58789042a08141ed87670f021c1c82b84b5063e1a2446286eb0e7a112c059847b1ed216b2158c1dd0a2a0ac4202c8e103bb14e4132868306f20c4c91181dd0a720c4c20285aa83bb1adc9058cc10a1e14340ee45ab8a720c4c46f45398a2a16ac92c853911dd16ae4708539a6a614e22b5c2f7041e4912158c2b105ea494446645398d0609943dc85150a56169c47f863f11be1e2c28487670942215457485070892113c2d588db0f7d14569a987370a2a238229bc67d0baa115c7ce91492202180c30280970b8e098c4e7451584ca1f3446f42b788ae090c3f78611056d134e20288de890321ec4c2442b85f610aa21dc67b087511d62ef856a887b19ec64f80bd08770e4431985eb0cde45dc2868d008857417478484228843134c55d440b90f624f2202c30d11950eb629e875e874f195455343538a7e274a181d11b1a990bf621e842a857f442c53442b78fd21f9208fc1af023d07f633d82b681730bf450e406391a63f2200cc67d00320dfc5778274803309d405c801900c607f41cf83830f720e9c57941fd8cda0e0c8998070803302e4031866d0cd20de41c0838306d2006402d82750cfa449415f85e70bde236c27881d30126062c15181fd030e0c0c0a5814704a64bdc0b0894f189218dc5898a75146a102c3c78736857f02e4031866d04ea19a400c912506f20afc1d6848912a10afe1c083532065018e13a801901720de40318405218a10ec1d68421057d10ee02d8275003202e41bc8063080a0e7c1c186370b3a2f34579853b053e3ad2202c2750032449405c837900c60eb446d840508432d945794405817227fc31b805b0b3a09d400c8063224a0de41d688db15e614346e58d28875b074c0498187031603fc94d406381720de41c083830032016c13a867d0c6e0d4c202812b075a0b9c862806322b2144415fc8db010a4132031d0c5073e09f42ce89ff0f72018c6d78bcd1bb637f47368d7b1222196415f819108ea0a4c14f8e1b1a1201fc01e80d91e5d0eb613a80b906f20e0400c867d224a0eb431891590a22236c6c287730126195c5fc81f6875b02e431b805b0b3a09d400c912507020d4c1d688db0a22383c3069084875b0de433e80bf03a6024c9e483b505464a540a58147022e00b420a83f319290d4e2e78d851dbe440430189ce817309d400c867d044a0b9405c83ad08420d4c57944218cfa0fbc48f85ef0a2625cc3d4842087df17cc99a848f092a419a1a9c67d044a0b94885835300e10eb633e8275044a006417283ef075a2bca1f7c67d0ce2183433a85130a224af44b943ada2160eb205cc01904ea19f411282e505ce02e43dc85eb06a62bcc550860d139d0d4e64f93068173173c33e8d9f0ce1006613a80b900320d4c1c1837907de2bca1a9c67d044a097e87981299efe01c200cc0b900b609d433e8d2b0032175c32c86070f7204a41c0866d09f2123c06983030361006602d8275017218dc2f385ed0252167400c839f04bd0c0e99383a7029618f2094cd2b0cfa08948798070817304a4579805b04ea04a405c85d7087608f633e82250ce23dfc7c286031f7a1eb205cc63700b609d40948303090219ac21d8379070619f428a8f85091a08f405c8352847b19f40e783b50b3a27fc11e448184ea04a4181843b0cfa07ac240425f93fe167412f8709265512064ff863700b6167402d827515fa073c4eb820f1bb60e7c11e443b86f20e0c1f7c53b01d241dc1e3801725350c0e33e82250ce219d47bf8f850c061454181853b18523ef2094c05b0cfa04a42eb86590c060f640d843539e7a172432b8a9684bf167412f412980b609d41f7843b02520de41b483531afe18ec3c58f0b0e1a282408881cf031606140718161212e055c44d84db12b110ee13a83ef0cfa08947c290e287df34ac33e910b0a120f640f5867523721834307860313fe0e0497487ab022e18f21e4d0291c1d07760ee80d2875b19f433a850d0a1e24443f0439784d24cf4643427584ea2372197c935126e250c49d82f90a520cba1a9c941222a26a2197c4df18950cb62f3880c85ff442c9748a3685532d7c5df824b173109d602d9353123509ce13487ef06ca49542478b0884db17f43ba8f0b240509969a988dc84bf27fc9d94019839e0064995823d9892038c0a3818a844b073c1d94019a5ee08fc97589ff003200a41d9865512cd) (ReplayFast.packedGroup 6 0x1c0c37c866504a618b4340864905ba14c43b785ef0bce2b544258a631f5611148ff84271e26157244dc96d05ba18b450c876f1392384c103900114c6179c108890a90cf15644b6876f0bb2219a43fc55912da1dbc2ec859315ae219e9848c028ab328642ac859315ae4cfc3c58f0b10ce080482d89c890cf28642ac859315ae4cfc3c987230f163c2c2e9861b00b627244858acf10a33b7c54545598ba62864298876f269e15648e3820113923cdc56b862d213a352a3acc20f0cca1bdc3808759240617fc632476f90a22a2c62f88511516219c01086310cfa382c30d8e0f0ce212441bc876e90cf28644288a8b1392089c01086310cfa320c3388ad706d2257c99f4851804218c4641885107b22b32428cad71aee48e2427d0790e0519863308db69097081c423d2a51f6e4a02421c2e105ba259240dcc3d101f374420e8dd48fd32d941c88ac501a51f9610c8217005d1f86032808108ee3cb23eeccbf137e081c4b247bf85fa44da3b6d087160d0e5e597822d148d01560288055002e35443b6926f25ba22fa139c67d06f209cc1cb4799948e14243cc431b8a120c6a2f2c3b508ae47642f243f18cf60fc218ec5cd063a4d343038eb68f57419c35743538ba2358a15bc61b056e14cc7bd82691aba0d4c489889520de4ebc74c909e8f531a0c442476f8ede3b723ccc68303820c6a150d34305423ada3c7c57721991e1e106872b09aa11f49da83188ee743240f8475f8a324b5c27d473f99fa24c2180c2db06011c260688f828ddb41147e446eba08a116a36cc2c706c11ad64ff92eb193519be06b88ab0db1198e7f690cd0cdd198624a86b48c9737d423e8dfa8c73164c32546138bb614b497046118056027c65689ec8c03471c0178219112117d622b8dbc879b3fb49798411079a13e22f4c5cb1d6917962e8853304ba115c58245df846e29622ebc5d90b9314cc35c45ab95520b7c4c145a987ca0fac453458f9aee31622c1c59d1bad14e617585a51bad148e1eb91488a2b082c107893e8a23083c105893c894b289c252437d86fa345a22ac45523b113c624e8afa86e70bec1b9937f194d103676a840d08e50ac631982b0880b0bec1c4905c87b7182474f42b1871231ba061c075003e173404b86370a860ac41ed809f0186134c24e85a52772148c84581871aa203fc2c18f4508090f6e03a82b1093a150c31b85a507b60bac1a48e2d05c24a8a1edc075003e173415883db17923ef21edc09709e20ac403a801f0b9a18dc2a183c707b62f345ea44f180ea13c415886370a8612742d2927689e30ac404b81d100ea0bac31b854309d2169428b8349043a36bc7168e6b1bb603840ca81bb0da61a941258d2318fe331c684426784ce12fa270ca170d65134e25f886d04c6405a158c097056201d427884e109a618ea278c0970562027c31b80750692007c2a183db1cce13c48a4843509dd0f6e04f827d0b4a10fc20b844307b513c604b82b100ea28fc4f38f23135e346a158c075003e173415884571e7a01d431b8543043a0d242ce836f1bb513863118a3489a71e4c391878b1e1634d48108acf14690f1e0a8814b21150ed62e683b51d560c721dac16f0cc10ac64c1830d13cd0aa628892ca847b09fc58d4075812e0ac411e867d055217542a691011b3e18241cf8075039e0ec62ea91010cfa367c2a68609073e3bbc750809f2116061c07f83b109a60eca1d8d29b0d7219b4834439f8cfa0de492e90eb241631f433840758cfa17546cf9101065e288403a432fa28a02cc43640758cfa17546cf91010a9a027c31b85432116061c08880ff078e01d494d832f179a13c42b0859c865f0e7c20242a9812e073c04b82b1047a0ec41c0838306f2150c10e84e10cfa0cbc32c8d9f0a2a0aa40c580951b062bb2154c3b5028e0aa2197c637012e19f427083b507620de49c88383070208f415885430cae173429c818b028e052c28a832f0c6211b424b80210b4a26e462989308ac314442f791588a7311c415845158a8628d4810836f1e6d13861d884b581e640aa1d8c67d047a025c15883b30762025425a82ed142a0cbc9a99020865f0cbc186820b14d50cbe51c809704224d4c19744b58cfa173477792c08763025c15886370cfa0ec42a1823d013608741d982d70316061c0888d6f273e045425a821125423dfc0bd83c70c7e1e4434985f70bb219d433884f50c6216742d48dde89a7367c3398671035e0b2442344b58cfa17342c18d9f253e213c33943c79b3a4082139c2731fcd01d6845809f04fa0e5403a85a50886105c21f83c707b6175461a8405a28a21b40f7904887b731ec3bf8d06878f2d7c3bf8b6680eb01d47338daf1c9a34240a48193185600cc63f4075828e052c6dd8e771a2232840c9807485530ed40a582a88137045c04d431f812a062c5c59148863b115c4d242bf88ae05a427e423d812e0ac411e86b704ca145c15f423d812e442c18e83a906361424286850f0a76025457680d318d60b24238823c863b442c34185cd1f3a3aac301884b057e143428784a115da17ac11e431ba216075c34184a110aa12644d142bfa216128424c89508563006410082b1057e1bfc81042bf8c7e1e2c785801904020afc3ab8c18857f275c158c0970a86027413284db0032075c6a8822103de0ac2132c26505ca0afa158c2010a8618fc59c878b0eae))) (q (q (ReplayFast.packedGroup 6 0x70c25684170b320d2414f83350fea25248d8877f1a05070e18e816b228a12fc384815b18ea02147af8219211603fc092816710de1f941f291d9013e32b403890b10b220d6424e88090b4505ae0b3815b211631d407f816d010a027c30d816b0fca0f9465691d9208a0d7c70390a682d721b4161831d202d059e0ad908b18ea03fc042861b0c1a183c3058d5d02ce22441b6864107ce070a0b3c16b02b6422c63a80ff02da021404f87e507ca32b48ec81671c0e05ea0b3c15b211631d407f80850fca0d64320816b0c163574307860d0c3609840b3849703872eb42d1416b8c1e056c8458c7501fe021418e809f097e45143f28f5f195a405c36c817a82b7056c0b5811502db05b42998d5d270a1f94133802e82db0f9422a416b82b63bdc308809f0312068c0ad93850a66357430d8f9d1dee042c93790a7021a185c32d83a719ba1144459415b9026070c0e8809f02d6056c0a08189018a0c7404f85d31c6e3cd475887e502da1bba0b5c1d1018a0c7404f85d30286062471b87e5039a05b40b58f0f07ce377425680d11c1245120adc1c3060a0744062809f0c0204540c4816d020a3c3c0ad83e709dd0c1618e81d1018a070c71b81cd813e15543f292ab1e1d070e0e681c303a20c7404f85d304fa186c013835907ca14d465691d906da3b8c4d884831e523eec252834f082e380c1828261228a47c47c386c10692007c14f83350fea1dfc682856719cd0cd6640877f1a150c160e88449005649bc09681431d960c14319865f003e2e3414f8613003e2afc52b836b150d0c168228305071e243c19a434f8b32377218ec61b0a990a7e49980e796760c74583867b01ce2a1414f83f1165d0c760738a85160e19ec750926b165d039e0738abd14020c741a78a5506d60dec499437d84021c8c565434f92660d3c1b4831d1402039c55e837b960e0d8e1b181111e9a1bf47858f390e3a12f47f04363813e422c0c481b707350c7650080e7157a267418e8b3f0fa63d24785871d05be40041cc8a5506d20d3a08fc63322ee19dc32a818b0b8a047c0c3431d960e039c55e899d05be0c741b4836b14aa0d3e59d8f61165d0c7650080e7157a0e6438e870d1fc2094c12a8b430a6608ec59740e781ce24ca10ac7ef267a3522073c34f01ce08541728c6b167508561a7831d150a039c10a80cf02ce0d8c1b2860f04d217cc8014215869e0c7454280e7117a19f44b980bf042a2f9c44f8b2e869f0c741bc8a84863b039c18e85d30c363ad459d431d965e2804073831d0b9e0d3c52a88bd126619f476f8d9f0c0e3294550891106f64474381875b167e039c0e783b1041e1db21bdc67d01ce22f408881cf07664f2446d431d967e0d3c5a18a01063a189429588290eaa36d218ec4b1163d039e4998a0116761a0c4ce88bd160e1ea459f837b0e061bf437c8f3901ce0c742e692b11dde022c04a8c850752094c2dd85eb215d039e59d8683133a2d0c14f80e715090dee3d48b3f069e41b452a434f869e1a0c59d434f967624cc577837b06820df445e88ad160d039e17b825526c60d3c0b0836901cd0c760eb83b1093a1a0c4428b3f0fa60c743598f9d15d631741ee821d17290c7618e8b2e8753280463582d703ae1a0c0c5908b011626744428b3f0fa60a3437b870120b63d243cc8f4f15090a7e44283a9167d039e63581d7030a04440c380e701161dc416b8683053e26740528885167e084c4e8830e853f31ac0eb81870d060a6c14f9129167e16741078b9d1d69231623183ec9183037438948bb8af20b4c87348b989ce2aba27dc5090cf6181c30184fb07b219cc0d682d5115922be2d28bcc8e9b13d43a6478387761e0c71a808e9137121c67d487f80fe4012433c21d10962e72428cd510435213617d8dc918450026004818a9097212c4fe820f1289212e4fe89988d5718dc355805a8eef186c33e8fba8edf0fac12e8d3086e718bc340834306e63c1231cc62d0c711b762e985331dee09a412e86dd0476363a167c22d23ee0b6c9ae423793920b3c545823714320d041678a8b046e286442683ae846f1dbc11b896c8edf0b3c545867d084e44a456847538402006211bc23715a6157616e822d26ba47da2acc2db10950b3e2ac855d15aa08dc569876f12da0b7c3f58ad70cf218ac2ed852d0ea60b3c50c45598ede25b42ae85588edf109c56885d30aba2b5411b8ad30c360b843f5876e8abb109c568823715a615743bb8ad70c3e18ec3c587911e161a4c8fe896d0b4630e41008f371e9228642028a628eef19e42138ad10b96186c32c470b8e421a4c8fe455d884e2b442e5861b046e2b4c2ec855d12da1c2c3b7cba715ad1c2e16f85ad8c3e444a2aec42715a23dec531842715a23844129823715a615741b48c9b15ae168c78f8c390f160804888455d8e163f82213c543004108de010876f0bb2109c11b859315ae21443ba87770ece1e3431d85fb0bce2b542d682530aba47c4531455d846e164c56b88510eee1e3431f876f0bb2186c4e4826d12da174c2ae84c51e9921463b785d90bee1dbc2ec89c9046e164c56b826d12da0b842b28a8a8abb1c0c34985f705c22142136cc0304da48c211bc2371581156656a8a63088b0b744254237884e18d4298861b109a0d649c583eb2402254c11b8a591599109e2ac896d10fe219c56b889b151627241038a1923ee) (ReplayFast.packedGroup 6 0x1ddc05081cd031209f41a181c303120cbc1af8a49267e1e2c785831f13e10d7e62f85d9153a300a197c18926a6082c89389f2863f06249a9928114f9070e18f89f7063e275c6c085d125ce0cbc18f81890e6e070c4f8432f863e0734050818904fa275c1a189b2863f0734050818904fa0c7c30d832f06b21a046c08fbb0b9608445374359831209f40508b0306862a0a197c31f0c3606243bb867d0cb2172c2228b00863f0c7459b80a115fa4b9c59a81cd031209f41a1844514f9074e0e9831e863b0624612877505ba17e213bc2dd109d08d6050818904fa084454041cd839a08d46c08b26846b2bcc1ac8777164107365798189014217342e88235164a2c8453b81c385ba082c37d418984ee070c1af80a10312073419785d50762153488081d3038a18142f586b8839b06240e1835f063a0734593807516410cbe0e1835f0baa0624050854d0cfa440430386090c060aa4550839f12220cba1afc1cd038606244c9827700ea1ddc4c64277831208be0de80a0839b07340e181890d0218640508fbb131a27d44ab92e7132224fc17b85152489073640981c3831225dc0e68a2b03861a048948afd0de608bc58041cd83861a048948afd0de62c041b98a6f0ad6275a0e1cb0303ce1e2c78581c314de275c3a98f4883872bcc050936f00ea28ac57e805b0363080479b89d6831302840c48af3039a323c0c48a6f038606240f381b10f15079e5818e650c7d06c67858b0313ae3d24100805b036107360c48af31536070c58181cd0142007c51585a70c4618ec3c587890e1a1c1c13381e714dd099e0b787168313070c0e682670312030c0508ab9149e09dc5278ab9164e099c05083b502de41cc4fb8b3d18ea044489081b7223a0804785886d0e3a393a0c4c1c3039a099c0c4835f167a2c9c0508c8f150615ac4fb435f964e099c050809f076a452454183d706be1d5440b89f716320a7c17b87fe86bf2c9c8e78817053d06260e181cd06be062452f8aa904ce028404f89bd06c62adc1b684c909863d721b6cd6122a613143d04363a292205c1eb83c115690d7e13380a1191e0d669a989e68313070c0e6826703124d4c4d941898386073413380a1013e0d644f386ff040206221acc1c3039a099c9a980a1013e408431f878b0f221d5c3498359040227ea1acc54b0a462a42133c0a1024a2acc59b826706be29f41ac89f086bf02840928c8f16410d66050812516260d3e17b863f1eba374c1be879284cf02840928b3715662c8400f8a49076a29f413389f0831312fc1a7825302222a540c48e5d0e390d3e7a686fd1e720bdc25f886d04a60b5c1aa8a4502c206dc63a4277950627dc133c36b06c507364bb81c312c607344c685d1132624fc05089830686255c13383e7226e263c30f863b0f163c2c7a4820104ed099e0e1898312ee02841a1899312c607344c6893f12ae0bdc6b28dd30402099c13bc98f132625dc31382e10fd62642133c61b0c62205c298801f018a2a3c13b83eb0b520eb453041cd93264d4c49f41c384ce02840e689770686255c4b182e1038625341b58eff1ea2263c38e8f0b127e390c82d898d0402174497c41c384ce0bac4b181cd127e0b840e182010a2a26344bb85d125f2263c9c9859912e225f41e683fd09ba389c3238e3c838718bc17080a112ee0d0c4ab8f490e063c2c349871d0cf2070a1a1c3b50421099e409826684d718bc8f742678c3219e4065912916022bf42958a9b05c2499463289d6845f49644eb41cd95e6204c4c140a191c20284477891912460bd40e689291a4a496449588171259073648c861b0ba2196405088ef1232248c33e8679120624bc1708623003e175c3fd40a1868624bc050892b0c3e18ec3c886930f1609ac48c88e1039a23346128929018a099c1d78902839b0d0c470892f039a4d4c49441cd868624bc050892b0c3e2464491861b0a9a240c17087eb039a1fea050c26b069e240c17080a11c5a08bc80b434f868624bc1ac834f12510d661358919018a0eba135c34112060b841b680a192060d0c497892312320d64494861b018a0d7c319837b1c0602841f283eb0aaa16a45308953075a07d44908d770c420fe43fd83690bb2198433b40a1868623843198919018a174430d892f124602842af892d04d6233413684450bb223e417d91fb198a3832135c61b042e357413588fa86f724bc48c89231256168c3f583e7014224b21b6c903068624bc491891906b224a430d85d1018a18cc170835f0ab64e2c1f585a907ce298410b83d11a960bac2c7435f8a6614c449687eb12550d661a1892f069f4d4c4704343923218641a78929068644ec48182e10cf219642ea8515043a0bac6eb4343869e24a430c891906b219141a18f9d11c2240c4968db505c249921acc3591d8244bc1d788cd05ba0d3c494820b05d608746e643598c32204448c434f8c3224642e88ba6866b1744317861916e6380c29883eb0b52185c53083d119790c1610382db0eea1df4174c6f51e161c8c146830f08d23d940c983be84cf246449182e923fa07362eb892c83873d4489a85f682db18b4324416b89ba3c1a0b3c8810006402a0adccd50be5049630d8e9f02b6422c63a80ff02da021418e809f04fa150c0b3816b097e451410c87e510de3d7c38483b706b20f946569017024a01c40bd8f2923b242c42c891a9003e)) (q (ReplayFast.packedGroup 6 0x35c06c81c1189d017602a805d1bf2023c6ad803f0a4209da047c05d026637e202ec26b1ab6017404781079b0e107c686869f0dae32dc0968d9880bb09ac6ad805d1bea106401f8255011f04bc627405d82fa3664042826b1ab603f401f80951746023c35486d7037606540c98dfb1be2124484b810706660e1408b9249079e2fe402e426b807e09ac0be82779b323fd45f942718a3a3662135cd8701f6065c01f808f1fca1a8a12acd0d01ae3db211ad02113ed08be07e93c0843f11bc67384631bee37f423b83bd043e3f44203421f989e035c01988ab0e5905769d2815c83e7121c25541e7883a07767c88d0c83a7134411b41cda61e37d20e0c1411b3106fe2f08dfe836336446c3418981f604bc6ad411f884e0f7a073c12d1ab502de34e8d0c814304f46ad409581aa2e8c07980e901e203b46f18ce71b32313c03d803300be02846ff80b7049601cc6df841701ce040493982e3023e37d48a080950aaa190c3528de1118a0abc6fb84770d61047e0508dff01e6378c0768c4f01d2339c05b92730066035403984170f1d040620f841d1be637f40df8df481cf06540c98dfb0cda37c2062c7870266356a050c0ed189e03a4673803301aa02840629141016e01ca062c0c51bf202846f980f31bc603a467380bf085a3b7476a83b71bee11ec22587430d5a0b7481f40c581aa03b40748ce701e236640508df3189e00cc20f8f6d0dbd02de34d86a501da313c0748ce70066035404740a181e6378c15a80ed189e017c0748ce7006601ec0788d9901aa2e8c9878df508fe02846fc841d0dbe1a646f487391be206540c781911bf6361c6ad8c3f020a03b407880bb016e30840838333134207c427990c881434c3c6fa847f01e6378c15a80ed189e017c0748ce700f603c46cc80d5086a028435886a5187e025601992730aaa025410f827d011902860788d9901e603b405d8ba3032a064c0c781911bf637c46c38d5b1ada425c2798ff102660e2481893c903e630fa04acc5d10c6347a035cb790cb10156050818904fa0154108806b1366062406282f5240603140c481b1014209f402a821100d6297c16f8311003e2a0c3818f0b0d261c7491a406b80aa025407381c100d502560358189018a0dac945406b83a6031402a818905be30bc9964055818a01ac0c4827d014201541a18101012a079c4d94095831201ac02a80950b9204042ec811e820301ac02a8189102e03140e6855d03a502560358055102e03140d88189012a0be40f381cd156632bc0e9409580d6015440b818904fa02841a180c5062208bc53e80c315060ba44d94055818a06c40c48aa900aa29dc1b5928b13cd0156062831100d6028411a8b2701862c8404a80551c2102560d8818904fa0284062806b046a2c9c2d586230bb21fea02ac27125ba221429993850c36173443485c108a2015444a81dd005e197c1c68101012a0c0a02ac0550edd08d630c867913e9079e16f836b0d2e0d42062c0c5134e0314050806b031209f451f8343140e0bdc11a8559040e480c526870308ae1be440b866503ce094c6578feb149108d606281b11421079e0628a4a839b06c455a41739e26413c25d411f85b60c142fb40e783622ada062c06b031209f405081cd02e6186c07389f70cf227d44f381d31366031416f811f13e62b1c39b853304a9039e0b9861b00d606c40c480a101ce19e44fa81e714be29dc18280c5023e48c411785d90bb6172411a42558bca172411d85a90bb23264385839906d209aa0f3c18904ee4a020e0c4450311047e2c9833481cf01ac0d8818901422ae45938359023e039c40b85591679047e0c48207164e0d640d88ab9031202847a487031e161be43b286930e3a0b7c748875123fa3d941cc828d04a6047c59e41738312079c12a8173164e2cdc1ac82131ee105ce30c80a100d619e44fa82e914fa07040c481b115660b7c0508f4902e61c0c7858b350df21a4c38e8e91051a47f47b2839904a6047e04585d9036e0da408f42e98c320284035867913ea06c40c48213210e1d743828f4926b2297a12ac9f703ce27c40e9818903824d6484341e783ce27cc4fb89f100d6062413e80a10c3219e441889e703a614544d988171fba1cda0f3c31d03cd08be050806b031209f4591834314fd079e03581b1031209f40508ab316422ccc1a1881714fa156459a41cd831207340e98745204218fa0e9c1b11379073603581b1031209f40508207039a2aa41a18a5f1e921c143c98d350c7d073610382db038618ec78f85fd24061c0c37186f925060944143828d183600cc33741c385b6081c3c582e90f2501ae0c481cd1606275c10381c300d628aa0e6c189039a081c4eb41cd93ae06240d88a9b15e602840e18a2b039a29bc9458f4906d21c0c64d86930bb248c20e6c2fb02de39c41b3836904a60c020e1c18903622a6c16d8af3014247dc8008fd90e0629bc1b486f902de48141b2406b83622a6c579818904fa028431b830d03ce2bf43c5879300d63c2c3918201061e3d240888cb914dd06c606381c3031209f4117807514562bf40d8806a8383062413e836e818f0c7c05081cd031209f41a181c30eee07040de87b900ea29f45248b350c460be412a911f0cfa158450a870d0ece031c1aa851302c2199a0e0c67d0eee13842e6845703a607047778eab0b82171c9238002863f) (ReplayFast.packedGroup 6 0x58a018c04d1bf600c46c38df9033602846fa404d809a339c2338053018337cc051c0331a3e02262638df880a700c40268ce7011200cc04a90ed00a60f148b4904b030a0fcc13f81a90bd63372018c0c109ee02540268ce7014637ec2338df900624a1c0d18beb26d6366462787851be500c60198095009a339c6fc8d1f136200c4023d36b018900c60608095009a339c0518dfb08ce120c6fc8089089205fc8dc8d99032a041c22e8047189e037401840478b4e0ab402380e3005e09f413181e10a82378412c916f025d041e0198d1f078a0312060c04d19ce120c6fc80331a3e45ec06240a388ce022427a81af0e9a117c015801b0a7e05ec05285eb20c101366fc80331a3e03046cc804d1bf6028c6c384f51d5e0312051c0c11b3200cc68f80f9031e028c09640c19bf202240838c4f02c237d420e8d0d018205046c340c1820e11240d880c11bf505860838c4f02ca065a083d3eb02c237d46fc81bb026a356c0198d1f020e3afc6fd41bb888637f2083d21b1db633d2026c449036237e406c81950376013436a8df30e6633d408341b1989e035c018c0311bed03ee0198d1f034a06ac0d88d98806337e46278095090600c425580331a3e00d4233846319ce37cc20f8254806337e40198d1f0062118c062c4c71be500c66278095038200c43ce9275276610941788df519ce03ec0628d86838337e40198d1f006a37cc20f80730d321cac67a8df503370f2c9918dfc83333e44039408b84fa36fc1428de301160a0c161809505d9065e0198d1f007609520b1c46303061e6c6cc41418066347c07c86990d361b24352814102c5062629084aa828302540cd81991bf637c4246888310e605020aec46702ba339c35386a90d4a01ec06c8f150dae32dc6c393eb031206bc27a8d6c831337d403280331a3e02546fd864b032a01743589297055a356c0d589b08307120c04a8183189e1104254418381ba060c34f86d7090602542558517037606546fd418381ba00cc68f8035090602540398417095104b60198d1f1bf204b42638c4f02c301346f9415d8066347c233886319cd04be16482d51bc603f46f8404d878a013421c8bf0825b00cc68f8ee5098e37ec6f990531bea10746c84107a7d637d207ec0e11f3103ee24180890066347c04a803b01f6366429081a3069a0ab407e80ab034237c4166802310e637846f18281011a37846fc86a70d461ccc3738cf51be60f1498284630b4e384484d93c31b7d03f66fc807b0906022404a80fd01ae036c6278de300e21cbc3a78df3078a4c142318e111f2903f6266847d00ca141207dc07b08fa01940198d1f012a065406c871303760ab436a89b11e2a06ac6ad84d5252d03160198d1f01f2066c0508df90a42366465b80a38da61b2c0b140a18066347c07c847d099a140a02ec4cd09aa02846fc4033806637d424280a31dba01743cb40a3806637d4047c42f1bf900ce02e80c519ce00cc1178d5a8067028c02a80331bf2023c6f9841909a2127411b40c5814600cc6fc808f1be6106402a849d018a028c02a849d011e022c0198df91be6106407e84730ba20082051c0331bf2023c6f9805d012a028c67380fb1ab604bc62b8c4e81f703ec6fb808f1be600cc6fc841909a23e2207dc09500ba028c67383f7006637e402a80fd1ab6134407d864b0a3a3664083879f1b0d041e7468cb681fb00cc6fc808f1be6106402e812f189e343434c872b19ea37ec729810681f701740198df9011e37cc20c84d11ffa1cc476c874b192613946c3827501fe3052062c1d31ab5023e9878df5006637e47588c4f083a00cc7588c4f00ba4dac673930f1bea015c6fc8d0d0d32083408c80fd01fe356c6c384d1192500ce06280fb011e00cc6f9805707863dbc96a85d1081900ce02a8149189e03ec673803301ae145c6fd812d0f0637da096d17f018903ee02a809500ba028c8f685d517462f52062c08f1bea015402e81490a2e37ec0628df3026613ac6ad84d5043e3922062c0550a42366428b8dfb0292313c06e8df5083600e403980c50d31023e274805480bb023c6f9805d19ce060c6cc81811b0e063c02a8095174603ec627803901ba06ec36a869d00e6105c20f91411bf21214254847117a903ee02e8ce70302361c02a8095029237e40968485086204bc6ad84a901f62e8c23384711bee3adc6fd84cf08f2140a096c1491bf2023c6f9805d19ce060402a8ba31bea10640968467093a11c475b8dfb09fa1334566412d811e37cc1dc81491bf2019402e8ce7030636640c08d87031e01f40278055012a2e8c052812d19ae0a6c86d8eb71b7e37846fd804503ca33d439681890d0d04b604a8ba31bc603840dd86d50e6633d46fd82a1090e12a4221932a811f017467381831b3206046c3818f009e0154987808f01cf3ac4627408f9bea2e8c06e81bb0daa1b5c34e808f1b7e3c44125841d1bc637e466b8bd4811f3de42378ba30aea0a541508de31bc2192c69d405d825a361c0738d99011e313c02e8df300aa2e8c0ae8df9086a2f5423683ed0aa2155c9d9415d810a035c04a930f1bea1074686869b0d3e1a9436b81bb1dca064c6fd8df1090e279442981419bc202446f1412d81ce022c0b0818681cf01540be8d8701ce065c28e85211bf637e47e086bf0d964c6a047c05d1be602540a48439025e05040ae405d80ba)))) (q (q (q (ReplayFast.packedGroup 6 0x236c0268127056249b4981404d800636640d2803122da425c27f40439bea009c6fc84cd1bf6000c13840278006366409c80068013000c6cc8007027237d40018d99000e0694018800922da425c27f8df9099a37ec0018ecd1b3100260018d99001237d46fc84cd1bf6313c20e802724da010c6738083071e217a021c0031b3200c46fb8df5077a11dc04a8d0d090e1a64441866d0e4a44fc22640279bea37e40048c4f083a00cc68f8035004e09546734027800636646fa8df9099a37ec018817f09fe3b32004c0031b3204d4003cdf5000636646ad8007001213440a78df8801300c46fb8df500121afc39d8d38801300c46fb8df51ab6009c85d8417077a11dc00380331a3e03dc03280031b32020404a8ba326f60c646499369062237ec6c38df11f4236fc0208009089a1cf434481e103ca37843469095059a0d7484983a1074619ac0fb82990cb1002604a808510b2000c6cc80311746169c00440278066347c07b80311bee0ef423b80031b3202545d1872d0e621cec76c844d26f60c6464993690b4e0c446fd8d871be2021442c8009a27e1a3484a835d074619ac0fd40079ab637d40188df70066347c62780350012009c00390ba804f00240198d1f189e00d46ad80f7006237dc6fa83bd08ee01940018d990102105c20e8df91bfa08a46ff80271bf6067c18c8fd50d7e1b1c0f0873b0e6a113420385a7227e178c35e80df01ae378c67382912421009e0018ebf1b3100260048c4f1ab637d40018d9909aa13446fd8df9004e105c75f40279bea00c46fb802708de34e467380b70e7900260198d1f189e00d46ad80311bee37d41de84771be6450400484d11bf234e439e872907be150c6fe843f0041009e0018d990a3202540f9400980863ff4003c7310e6a3b643508d3f252d000e0018195006237dc0198d1f001237cc0218007004e013420b8441085a313c6fa80dd00e61a743f0404d804e00c46fb80091be60eec0198d1f000611e402e8ce700a637d43d9804c80a702545d1805280bb0eec4318e350895014e7ed801b090a301423883a520ed013600380311bee000c23c81950102019405086b0804f00240604007800602540298007189e009c02693251be9013602e8002804f10c42208df5099a37e2003c0530006001c0478df5099a01346fc400780de002401880951746009c8a08dfd090a104c2bb871b0af637fc00380e505820aec6f8832b1bc1009e004806f055a00cc6f98003036e02540448df5090a3f6c01380d301f60552044c0331a3e010c05680730d320ab40188df708f2025481e87870ac6356c07d81bf0912056c0104053815a00cc68f80091be6010c0188df700a6356c0458c4f011202346fa9141033102361568095090a3f6c2098027202637f46f88577058237fa044c0331a3e00246f98043006237dc0018479082e01cc34c872b1ffa37d421680888117014c6ad80091be600cc68f84c7027a37e2029c0331a3e294c78a86d5015a0ab4001819500a5002600181950066347c0048d5b0116294c78a86d5011a0ab40568052811713540e640099d62022c6c381b7001202360188df71d62313c02f800308f2065404088c0801304140d580850066025415680d3091237fc15a82c10576378c6f88de100124362045cc4f01ba00cc68f805f006237dc0018479032a020480886c30d9202d436882ad00a706e41ca82d9202e378a01dc035001b1b7c79f8844800700c46fb8dfb000611dc6fa809120a637ca001c03b1bfe014c6fc800d0202000c627400d807637fc0068df10326014c6fc80311bee02040198d1f0006313c01a80dd0dbe041c34d869f056636c435286d71bc6022c6738291098e3de46f94003807637fc0068df100a637ec0db8033012a0384062808d1b62028c00140c580a637ec0328df51bf200cc68f9053018903866fd8053036e00cc06c80e119ce378c0418071014706cc0ac408d807637fc0068df1032600c46fb80810d621a9439c86d1011a022e0c980331a3e33b407e81b904fa378c1ca8d20807700346f88193006237dc04080331a3e0b040488df30146339c01d80d90116039c083c05f025d022e0488df300a637e46fd84170116313c20e81068117028c67380331a3e03640488df3001a37c416081931bf600c46fb808120a637d403286b11bfa1a94794808b19d9028e0488df31bf602545d1812d082e121c7bc846f014504b60068df10582064c0188df7010200cc68f812d189e017c01a80dd025f3c5c36f412d812237cc6fd80951746121c7bc846f0872028e1d28eb7094d024602980a2811b339c5fa8dfc801b00cc68f80531bf2031407380531bf2003420e81cc801b03740198d1f006a37ec0da8095090e22046f086df0d361a940068ce7011a024413e84b51bc5003634d86bb0d321b9c34e80dd0066347c01a805f036a025424388811bc20da40188df701063de442c889b10a609f46ff913f055a378c762887f04b6426c006818f1e75041e7f48df480a7014c6fd40a181b203744da8ce680a702542438fcd009b10fc6fe4031806245fc0508ce700a636640198d1f009a37cc021803103060574627914104a9028623380531b32060c0184053806202540298ce70906119c0c44053809a00c40a78053082e3b548a04053806600c40268d1f029e313c6f9804304a901360188483086a) (ReplayFast.packedGroup 6 0x4434132816901420e04057863d1222004e0a58012815f215c6c140ad89f61532055c5090cf60c4c05180a509f21174015817525ae02ec42a89a2814b183425c8bd30ce5028e284867b25da13f41e48607096e3a8424780cb08b9028633d8c6b18ee244204dc20f1659025624884928123164c0b6408f89ce0152046d2f70ef20a92031c0632049022e0128015224a086a044d29d0ab502161ba836080c31964304836080af04942e8861b0cb219ec1a1404f8b961962025c04b040a011e30682fe80873c6402d402f8a66090c10b8219270e116401740418ba2186c09283431d6a007c17d92691ce100fe2e58dc119c500c62ed82e107a9004601f80410062004416e91130bf644f42a340418062004401f86ff00820874018803f05d624e41708dd509be24ea020c03f002200c410e84db210617ec86182eb0dfe24e417084c91b9a052c68c403f8fba0b840208011041e00fa020c0310c42444a01fc20b12750046018821d05d6210c01f80110b3a16942b1804100860d2418880471b26050c09b814d1a32355c61e804f0c4218ec3c98723073a239a027c0f7006a105c9bd8ed90d3e01cc05580af023a10bc6e84047806200fc02088430fba0e7438e871f0f1a18ec2fe8621098a3c2c023404390860bac0218da2808f0c2c4f14043843a37341b781d10a35010600885a5082e167401f88430062087417580410086011c1a4804f187a02140308d5702623464263805680c3105c03086de810b00e402bc4371b9d013e1048417008e06dc26d804f02ae0c9402b82471a3a10dc2638de480af300421b84c718cd013e02b80d501b203745f7836f009e12740524057882e011c098856300ae02140448c1318e631a42bc93c509a2313436286c703c61a3c39a8c370461022636f82470d32083404485791c824f146b940899ab24f146f340858aee15fc63982471bdd015e20b80470262158c02b8c130322048c2178c6880af04c420b85630dbe1a641068437010a10bc02b408588fe4f1481e8d6880af1b7c34c820d00ae35aa023c563043a373463180370dbe091c34c80030e5615e42bf8e2f1c4e137c0874043836e136c10e83110c460d2431d8dcd02be1e443ee81110d26328c74a89408083004422185a4802300fc4218031043a0bac6eb8e2d0fba0d2400880410086051c2628d2c8087087471680431ae2375c1048c7118920c8406e8311008e01cc030c699041a015e26f8d42808f18d45e08417083a33f471f4043864a04ec624404185d6210c018821d1bae1f741ce871f0f1a18ec31087210d263a544bf4011843a375c008839d0e3e1e3431d861f008100461888043043a375c0088041932a081c4fc40119c5a31c40a38d2d027635c43bd86bf0d763b6407b8061043a375c020861f1e3e1e443c486e3049e08ac80c89410fb60c1c008852f09661a2a021c1b71c5a08746eb84db00de017c06e804302ae35c408881911b8e089c19190f11c62385c15c80470b5a27e2023c1e5040e265430f8f1f0fd61f443c88c970bfe1d8c23a4043864a091c6f6403f908630c4018c2eb043a25a442585390b060154018896905d637341a4803f0fc6334a01fc96905d637341a4803f138a30943ba85f8807f00fc2748dd51bae2e4c40088e5098a130c4f789dd1a32373c60483e100ae045421485d9239a00ba01fcc250af900c64b4821d10960bac29c8dcd00aa0d242c188b519a5001e0238473000e13d40c34007808e061c8dc847308a6001c02392bf006205bc0b484f701a60ab401f803300862a4c252865303162894042801f071e19dc1698c79013600bc4539217066e4a3c2ce8fb4810b0bac4b48085071e19dc1698c79013600bc45392171096160a042c3491b9a212c7018891258e110c61f403f85d618c43198415003e0d2409589691c4a33dc6b38da31c56389c804807b01b200fc0c8847d1e61001e02392bf0062049404f91d9102631d48a4845302de05a427a8d9501a6354411081ef03da451416482c70cee18c431984150b3a007c1a48dfd000e0a7a023d2bf008e183402a805d80662182023c0471b3e19ec02a404795424afc069803300a9010e43c838f0ce500ce28483d905aa305a018c1cf0cfa010c95f803100663aac15486591b021ddc02383b315da127c07680538b4a2d8c028cb9d009b092c5e04047a57e19f46cf80f30cfa0bb446d8bfc8087173418d80c6806719f425f886d0baa47646c28ea105862a844d840318eee19f410e809f0baa476429b8ea107b6367c2278aa1073e244405982a6804f254c8b9400f8106021c879800f0fc500260048007a5be39b2001c003011e001a001c0310086009c6f98009189e000c6cc8095083e3e046fc40318086002462780031b322e8c0188d0d067a339a018c0311bee009c6f983bb0066347c0048c4f006a1a6c393811e808712140034027a61e001a004c0031b32053c75880c0800f000c6cc8007026a000c6cc80071bea313c004841d027237e2004c0331a3e00d40138009006237dc6fa83bd00ca000c6cc80811746077485d83ff19ce1cd435d817f0d42361c8cb80f901be1a1c0898de304060eac6df805119ad009e00480031b32001c0188df71bea00cc68f8135189e04e46fc81e7008e339a004c0031b32001c0d28df50062025400480271bf213346fd804303be121c7668ec11152)) (q (ReplayFast.packedGroup 6 0x443400992ed035a22b2009c607000e002445285f10a1219ec48f910d115a06b42a484fc800f0074003881f0a1219ec004891f1b2e22942f881eb16ca18c4009910d0ed6230c0d680d310f23fcc9ef85210095007600380090c6244345b2805d003a00a4233818a8053002400388a50be2142433d81eb123e2d94886876b035a18f200ec0090a1222942f8910d0cf6247c27e81ad000e2d9431e4007801222942f885090cf6247c6cb8b650c62004c88693390052001c27e84f9035a034c079802b192221e40a58133022e0072015c119277a3054024814b1cd215e461f4007801200a4298861b0a124ce433d81eb0c62001c1ad8ff708ca1bb2003c5090cf600240f58d97260a13a498980290c36207c5b2863100561bb42e884a1000d00ae00488a50026365c014867b2252348428484e91daa052c0a485310c36247c318861500560ca432c858d0aa630fa014c0290a124ce400488a50be219ec0f5891f1b2e2d943188013221a00cc27e84f9035a425430380d310f201c4074816f182a0a8c4a340338012142433d81eb005218c401586070c2a1524376402b801222942f885090cf607ac48f86310026443497681ad10f222b493580a48053207c00488a50be2142433d81eb123e365c3188013221a0e447d987e9115a03a44178d5f1186052c0998117003a13e476a8fc9005a09ec2078fc9005a0ca40088d2f0dd900762ef8a228013007400484eb01dd00760558009008e03bc28484e9003a033498385f3057e028a00ed10d01560024077801d008e004c28480af00521834319866909f24bb484b84e90b4600aa014d10d0012007402380130a1219ec339803301a603b401483931fe604ac7954029a21a011c01980d301d20284284867b015a02ac0388fb30a0e307c2d98f430cf6004c0148658815f011c05740ad808e02b4057c60b0b720282056c0ab0a12443400e8009237203bc2748047002602b47b08c170256183427c85a309d200ae1a484490bb219ec0aa80ed0bd615bc844879d003e4e2c010935f005502b6055910d003a011c16a863c81570024284867b0cea004c1ec860d25da06b405588cf0a12183430180ef0cf628bc7d840ab8a12420400e80090cf619d41bb801307b2183497681ad212e13e41c589b1009703b479540478a12120c24485dc803b002407784eb008e0074025800901561f34284933901de19ec2748e49182a4c1c12e82750a0e166c3de85b317ae1962023c0ab003a17b402580090f9a1ba4009835b01de443433d817100e220bc7f380ad0c0e183451884eb0206011a056c0ab0b72012c1ad80ad0c3218ac30b40ad8cf60074055850909f216cc02587cd0dd244340b880711fce004c2dc93391fee004200ec509002602ac2dc867b21020ddc1ec86750c1a4bb484a8e11003a0042055c00901de02ac24c80a10c1a180c51740ab809602ac1ec8489014102ae284860d09f202963cb8fc8814300cc2f983d88097002407780130a1219ec025860d0c0618ac44f84f9090628bc6cf80a109d202940fe84a8814b142430684f9090619ec334931f07dd0286009867b0b96032c008404b801203bc0a48509221a00cc1ec804b09f21b3c41788ad15b641ec22c85b31f7a394430d859b25aa0084033cb6300c72f6c20d8bd680970f6401985090cf619cc009910d0c0e012c0d6818102de1964038887915b6172c2da8f430c9a0042025c60707b200cc28484fd15b616cc7de404784ba0042004d10d0a1219ec004804703aa05f497684fd0c1a00cc11e805c808f14240049339002619ec023804b1b6629c4306875e8097142433d804b0c1a13e497688bf071619d460f8c86809700240a286ae80130024023cf6106ee142433d8fb3072244340e88a9f196100a630d8010801300a4009910d0a1219ec0048efd182e19d430685d909f24bb42249097034607642f5856f008e007c14f804b0b3a4d7a025c81514a24b82023cefd069100ae14f8815147a019c3d2846a801307648868a0b034e004c1ec860d25da425402380d105a20e2c1ec860d25da425c28484f925e6182c84080290026074496b802b00960534008801d003e117414f849d0b360022023c50907b218344d884f88053142401485210f5500a600985090cf600a484083d90cea183430592ed212e4254708804700970d245ff404783a2069c45f930507164b5c03180171fbe4e2a014c48f005217cc0ec81cb19a900a624780330c1a4bb428488f30bda182c16a8c1f0cf600a422e802b190e074496b4029893a4c143fe401383b6012c050850922060c4c33d80ef0026011c45283c90cea0e0c576838102ea128425180f301da00a403190931c2202aa023c01300960c4c284867b014a02ec250804703d6018c3b54047814a128c28484a11abe004c18980bb0a0e02f4077804b0be616cc02384eb0f85011e28480a5017a128c076804701de028488180ab89d6166c120821d18910296023804b0cf62bb41d940a38f9a17ca023c0a104bd004e284867b002631ac60b8675059203cc023401381de012c886838315da0e0431e80f30025012e050850922060c4c33d80d1017e033c241849918ee1224025850681431424189867b0146028405284f90906142433d83130146028405284f9221a02b405580cb0c0600cc1ec89cf0b7a0b9c0748f428143028c28491030626) (ReplayFast.packedGroup 6 0x9b479b85d918be2902030c9cb01ae275202ec05d00fe0184040c0a11375018692082e1072a4e742cb80611026275203fc05d00fe19e404780cd1d8248fc1a2861901022ca452080310aba2cac06589848103023c91f82e10cf2033410792650a8e015424e880680ff028402e867909da490476080cd15560d14556820f0a5231b4507405d80ba01fc010862b1436020456e85931c260152040c9cb05c23bfc018855d14ca2b7c4b78ef7121901fe3158839151901ee16e807985c22582030c5bf24ca26ea02bc24d1e9207a415e83710db608c2025c08b189100a6523855d131500761a9805a802f0de433a80711f1500361bc867d04e609a4643925501260d940d785ea8003020400080170f16003431d861f0f46179c38e801d101a0da47a8401d8002005c3c5863b0c4221f200bc0b10102005c202801d0002015c31d401d81621e4c3918f0b0102000403d807f003a00a4100804b018222343f98061061e09a406187b5022246a404f914521163aec677404b8e1a020443287ed1912208413387b080531c340408001005209d44328267104232243f64029818222340408001001a018421580c2803b02c4386808100f2186c299801d024a3574014401d8a8602043f6886519120072014c04b00520182058c0b10f9e1f043ea870d010232243e383b50f4d0206040800101c6038482b40e39146001c44940e18ed21e34070408181ca186c04087a301c61e2c37a8001001a01ec03f88b71aea1f7c7de88a281cb02043d1800100fe35d445840c78a62186c31980d10be208e46d391db0b2a0392040c0e30f160204000800d072a007c1c480168103038c3c580c701021cda063c70d000200341ca801f191202044169189112605bc3dd40818ece16bc03ec5d9101a015202bc07d00010036000800d00ae01f631186211015015e00080570c7500360008057001a03849a8863b0c3e1e8a030c70d0fe6322441340578f161c34006800100ae01d4063807d0aca19f413e87df11621fdc644882b06f209a4030407d8ece020403f85b1245216bc2ff87a30bb21c3403e807f0cfa18c4338836906f20d5c0608826818f000403a878b0e1a031c3ed87c501fe016c3e08c890f8e1e9c02087d481ff1e2c785820120b61f02063c78b01631bd403d807f05ba0a2202bc00d109a1e2c00bc0b100aa1c346448007104d00363d780570f161c3400b800d191e20f202bc0010c76188441d40178fce2014000807b00fe005c3e480ff1082031c37b870f05160034100805b0f5e015c41e4017900a000400f80790202210400b80c70e1e003415b8836802f000403e807f1dee049440c801700b5040600080c3106d03fe03d807f0205038e00080e181b218fa058c10b00a900ee33c80e08003030400087b4803b208400e886a802f08046be40018202000402a400d903232243f340018c3202c403e808100fe19fc0008e9f1ca2005c14c80e31b1206040bf8d271b42041c0068e21082e00ec6308439098e3872071d2fd0c3219fc74f80e2802f186433f92fd1d3e005c6678cf101fe48bc67840e3800e48aa00bc67f01c601e4557807b0102005c728829719be0a4c67c867f033a06bc03d8081048a33ac0e892e319d2092c0768bf6802f4bf47288297052601f403d801719a2061c66581051a9e091466641078cfe038a082c1d5038e09844d84017a5fa186433f8e9f002e05bc9174017a5fa005c07fc4f51a25038e2738104802f381c753817a8003041c000400d8cfe05fc97187f8800339440878113022a128c27392670cfe14948a580170302000422181471d85000620b800109ea1d341e9802d024203fc03d807f086648cc2e585b71df246845f68cdb047e091c6724001800202c4040807b19b200345fb401789ce128c8a5818b01c641dc00b867f0a4a06bc4e18156822b01e428e88b882271274087c10b09d619fc30c810f022a044c41880071119044e03d807f10d61f3c0898848822b394433f88850b9602443d1807b00fe1f3c41b8871116e41c4914410f89d6394433f8d130a02043c08a8c890e1e1c443a386f900fe01ec1448c85022e1e8c08c816b116e20ea08cc07b00fe22dc41941178122210a08ac08100f6207441284dd104211942388d0e82270f748da410f800e1f52085c0070fe5041e0508100820b4bf430c88091d3e020403f884910d60fd44384103990a467437b410180aa001c44b40fd8c6e004207dc543002103e67bb82aa81ef170c78085c681df30b45c040e7838a0eca050c3470d0201540ed80a081c318cc8fd838923e23ecc0d7883f0ce1036602a800701ab015406a857310ba18ec3c58f0b093a2bd402d89d50402131418740d7893a015206ac0d509be2c3a06ac055098615cc86040cd8c5a487a063c623221d0316380878d22a20c22060c00700a900769c2801c80830ed402040859b92021205bc7bf1141028e06780a2816b14f464640b38c362c5a057c17702f102b6306899a81574afc24b40a5906a153a051c0d11b05028632884eb0c9a149451684431fbe345400b8d36805f0bec017874080bb193402a404b824a0ada024c2eb1c79011e31d878b0f221bd434980339d220c5c8fe402b87c644da014cd3d0215007601786dc802714cc11d81ef0bea088c7ba914880130b741038f532405001e0038009114a17c4284867b123e))) (q (q (ReplayFast.packedGroup 6 0x188458a80690c7e2c4c31f80d90bce18dc2e58d771fae4c3c89b4069a6a618ec31f9021000e15ca030c2191aba016a023c0551e920c242fe830f02220744326800714da297453d908b0c76070c4aa403b840209b406285d90dee011a013c63300aa19ec00380270c7e21ec4dd402780aa001c06a85690fe210f2000c0010d09003e25180548017165470185310c3618d40308069016a4abc037800b007636a42c3934f07c612bc0078889114e0fec054929911a9002e03785950a6201a49578e5f004e018470184170ac6002c63f848900e64824731930d0e6a1a8403d80831a1a342203dc59500d2397c20b8563004e12240378e0300c201cc9048e63261a1cc476c83e907c614c405a861b111201f44a940738a624abc97f8d451dd638b404583af12d101be034859500f630e2034c061004e16142ca8e030a6210b421884250c9e4bfc93a88750251009e03085951c0614c431a8589181e01a411c80271f2610b4212864f1cd24bfc6a29343095e44e4608899e804f102429885950b12380c30d85cb270a3324044802714b23ae2030c06f00c217640398d4080fb0c4407a8109021a35ec7908d8c80f7165429892af001631fc05a8e03082e186c31a85cb270a122c044802b0172298422d80f71b7a3dd413e877f1a1101ce2ca8531255e007400582391cbe02d470184170c3618d418884db01b2111c2e5938507c60fa405c80271112298407a8109021a21dc6bd8d8d1ff6398a030c59500c101be2ca8c0f00c310b42128e6719c60362023c0471c21015e28f8bd51fa642a2024ce550ada397a01dc6390caa4be2004c00d082e012401d8b0b00ae002431583f701422aac3268e1314821e3c3148c9b21023df426e83690a02135c3a48f5080af00ec050888f1ebe015a004c03b009200243268a40801313ac024800d082e02843158e130b3e2d9401d89e905ea2c2c3148aab05c2223c0048c4500de31e464d83691fb208040308b65188a01bc63c80d319360b441b48f1b0fae253c7a8852709961e0438e406f89422bd2030c62b198e0a8c51d8c4501da059a004c00d13d2261410e8207101e0022024c0a10cf218ac006841709d619347098091120a1ad4030807300fa01ec024800d21ba261c4f582f5040e002403790390aaa206a024c0a100fa01ec326867909d602440068a4307fa1374024407d8cf244a2039c00d13be2a8c5198b0d059e0b84116803112f63bfc6f58de7161e29cc20c84230aaa3792030c0a11ebe43e402bc071122900ee01d800d07ba015c030820f24e10186170803a80af00ec170803b001a015402b926522aa4bf439b4057872a01ec00683dd24ca14442a5403b8102003410783dd0a961d743828e4300ae283c326803b1ece297202bc62b20fa0d1c44583af147d00a61bc867d225202c2006c029001a00ce26c8054801b00a4019800d00c2008402a935300ad017605e80bf1139015e02b8af514f22aac58584df069e249202bc88f0cf62bd42ea8fbd0c12180c119400d80aa0034030805700ba173c2b280732256265a039c075093a2bd202ec05d0aca15cc0398dab14f101ce2b982f70c761e2c78583090402127400c405d8aca4d4c595400d86f2488c0068c2300ae010c03a89250f52245a02bc565004100361bc9223001a19f402b8c770c1e3eac65d863106f219f42f9867519e61eb202bc05706f219f45718f8a80af0de4911867d241619c424a85d905ae24441c389e10ff5010e2748264801b0de4006821480670174019403580ba00a40308b31006a2cb40218ab105c22fec92c8db50bb61d7439186e50e0a46947a8819300ad010e02e8061013600d62e9861b1f7a2c9a014c05d005200ce57084f100a900a6014803500c200cc02e807b0086081c0628f370dee286c8fc82868087004403d804300b63c4c2c0805b040218ec3c586f5050e094c6a991f1003d010e1038e031e6e15c431d80430f16283c37a91f1008f094c5f44043838618ea01ac02900660d2c030896f12c2011c4c2807b12ea380c4c3861f1e3e1fac348878b0f221e4c4c48f0b0dc61c8c02191a50402064c79b858b061e094415e803501ba0dc438a8072808f00a402e80fa80670174030807d002200cc023805b008601ec701807f13121fac4c3407f840e01fc04940478066262c53d8ab105be081c4238b310a660d4c57d40338402011c4c58a7b15623d2416f8703108e1be434980331661011e100804712aa3d2438287930b0218ea023c201011e297404980470c4229ca049ca5d003e18cc2c080551b7218ea047c20105ba01fe4278f4880fb25bc5468a6500c2017457082df05ee16b456e908f04da0da403e402980c2017401480210c3619f432c85d1158500a603f8029011e024c06687770032080479b8a3e819b15cc31d878b0eee3c2c00c82011e923cdc50240938052023c1bc80931af2006410080b11e6e23a2058c85b18d6075c147934910a1024e1bc8029011e19f404982251efe3e143d685d904da260a049c8cb040e3cdc477408f909a317c2ec8029011e09b44aa408f80aa15cc31d878b1e163d24100849d00b500a644c8c2300520a7c7018afa80ff01fc4c58b2d05ba1d641298c250dc24a0c113808f148e0e5c92c8b310bce2734501408f8eb2094c8468a7b05ee11146928b3126a20a7a03fc07f0a221bfa03fc985040e) (ReplayFast.packedGroup 6 0x12201fc67b2252169201dc4050722001c02e843a8017001c00b8029001615cc31d878b1e1600fc023803b009e261482d80c300ad013e00b80070ae618ec33d830d10f62aaa023c67b000e011a01fc67b000e283c43d894a8077241c020400b8052002c33d83890ce2176403487910d26001c00b85f700f2013c034867b000e005c014830d10f62a644428060801700fc01d804f00d21e2c7858007002e016c7a682f700de00344c484e30982302c005898680df1e2c785928080b719ec003802912aa21ec52e403b809e00fc034878b1e16001c021805b040200ec7a4895480874e14021406180d2005c2408aaa809f01a433d8007002e00a4023c40b137500fe00b80fc806319ec01f8885000e2494018804700d21e2c00388df184a232a023c097000e24946bc803f800e245a018c007122e00fc01887d90087128421d403f81b2005c0039239120100c60188097000e2492018c00711da005c02084210cba08040038f3711bd00a602a8007005200c44ea40298c0601540148a89007e015400380430052015433d86030196011c01f8055000e18cc027805795ea084c4ba4047807e01540038633008e016c100804f9e4628a2023c03f00aa001c021c4e3001900fe3158055000e2bec018c055007e00a6319804100620154003862b22e218c430e89ef0082001c5968041053e00a4003804305ea15141ee800c8087001c5238041802e007a018c0550c5618c414f86330082010c023804f135a251435b80311389013e02a862b000e45c4318829f0c66291c296861d05ea1e043b0924e808f19ec3159129133d010e3158055000e2bea020c055000e18ac4f78055000e18ac3198a470c5618c42ae829e807f19ec3018f9c805314a42968b40802f005c2b280170eee010400b861b018219f402d8029007e010c2e58533160a200c05381f104f2354a021c055018200a402180bf019e081448b40438f72005c02a805b0082186c0608043118e1dcc42889168087005c02a8029007e016c020861b018219f433880470a62010a01fc01700aa0304659837f18be002c01f804791e231ac48b403f8052030402080170c36016c3b98279007d010e827877302e6445a014c67d0082005c02d8029008608441988379241603041128ee105d9010e00b80410cfa0de4338920b0c360304057804f231d00a6020867d06f219c490580170c36030401480af0bd2463a020c0470082010a023c047002e010402d80550c62030442d80291aa22ba483b9162808f015402081d70087030448b40418eee005a01fcf131aa500ce33984950ce1005e00b8054805f0a6c00c4017805e00fc019804104ca075c88580c10cfa145c00b805d008619cc0518950808700bc885803304ca145c02080c10cfa075c00b91630132027c301805700310106885867d0176033c1c180e70086009c301829c806700bc885809d008e00cc1c088ac806700bc04e80470066030433e86710cea31ac3078d9f0a1a010405e82c3010a11c429d40478cfa0e0c7bf80e6806719f40eb80330083442c456403f837a00ba019c2c9019100be01780690f221a4c96c8c5e805f030403a8924804f2444173802680572d9450a8631094222b4013c50f12a1007646d867080271864015400b803a009c13e800b005e016a005c635003a009c13e800b0c3614c417d8617018e47c400986ab018212ec08691fa804f00cc0138055007e001c465403f8c6a007430d853105f6185c0208af103a23a7442880b2804f00cc013801d109a01a43c987230f163c2c02d820112ba0c3c08888c9197225d2017c2fb00de031c82c91f080273c4c827801320b100ae7de8054803b002c01380690f163c2c31b802b003a03640ff8d7710b63d24100805b09a6081c4c0401d804e01a43c58f0b007e3d24103802f0056049402a87a9003a48e43e5401d803a00ba01fc02f0056049402a803f000e255201fc03f040e009a01fc027005600bc034878b1e1601543d48046802714c430d80130e3100be01380690f163c2c02d82011e9201540038a6c8057009c034878b1e1600ac02d82011e9223d2015c0550f6e007618a8054801700ac0178531003a002c2ca8e03004e18d401f82fb1c960d04789904f09760184773816f11f9018630d8dbd064e42d201fc0690f163c2c10083411e92296a015c02700d21e2c7858531003a08047a48e0300564e54411402b8ba614c4015801d042e0184017800b1c06186c4a98a5906822a62017c02700d21e2c7858531003a08047a48e030c3618d418482f3007e018410b8073270a00bc5308a6c80e7009c01f805509d218d42e980b704fa01a43c58f0b0a620074100830f02220c241798595082e03640398083241901ce2ca86351c9614c400e821700c2380c30d8a1f14c204348178916807f01cc02a8e030b2a00fa039c02701b20e54298801d209e44142ca80690f163c2c100830905e60c3c30d863505d6015427484c91cfe0bf40fc8dc5194101be2f385cb0a620bec1c480ad1c95009e02a80690f221a4c01392d91019009e1bf83690cf601a43c98723004e44a47a8893880d301bc0398b650c7e03642f3918107222b1406984a100e618fc06c806f065a2d94003863b00d2188430e8b0b0bce186c66480a506521baa039c06f0c7618fc06c8621110e10ec05e84e3193e08da037c63b0c3e)) (q (ReplayFast.packedGroup 6 0xc0078017003710bc0284017803a006c2238003173a158c009800f0c06005c24e8fa5251a012c5f2866d1475006e2b1801a803f000c5a7800f16a6007c1228b50803f00740018b4f0026003c30d86190cae007c24e8b5500da0c8c15280290691007e0018b4f002e2d7a00ec003001e186c30c80528027004c00e8b63087e4dc200ec013001e007400f843f0099007e00e9371003d007600980030c36186470f8b9c802700742b18003001e008c0098417004e2e4c5a78b9d172e10dc00a8b95077200ac34c872b080211fc5cf8579005b09245c8402b801e3d8c5c94027803a003c3018653004e2d4c5b1824500562d42013c023001e009c009800f005a10dc026402d803a008c0098025001e111c016824b177500b601b84170ac6003c1dc824b048e2ee45d08579178611fc20087350d421b7c5c38143098a2dc2015c5790ce100960078b5f04962efa009c0230006186c30c8013004a00ac2d28be08057004c007861b00562d4c5ab8b5b0566019420c8b5907da118c2378b5d168a11dc01e80db050a1e540c981a1169a3afc5b0402b8026003c20e802784962ef2012cb4f172e10745cc40238006008c30d8619085e1692011cb6300432e7400fc00f00990076007801b17822d8c001824b1739006e30d86190b39005600f8b59008a2d3a001c0150036003c30d86530cae000c2178b6317820074035934704922eaa00ec01b000610bc21684c517c1000e00d84170006194c32b801d0042111c0a5806b004604fc5c0402380460c446168151171d008e011802518822eaa012c00f04922f02011c6050c0645ac4ed858c8043006c20b861b0c3210fc2ce80210236158c30d821d0d2a000c0078657004a055c01181ed19fe4bdc165831110be2dd419c80268047046c0ab80f10c0a180c30486190b221224011833f0692072463c402797be13145bb40258c36314410e8695001e181430186090ca6186432b9347209230540a1859101f207bc8a2848901d212ac8448859067e4dca010c61b0006003c010934702622dec1248b7c8043186430d8003043a003c329865700422dac5b88025069204dc1d98249011a2dba012c00f16e20c941248b6e8043000c00d843f004213145bf40218c363144007813700420c940128ba504922eea012c00f064a131c5d48249177d008600786530c320d249ef83b2803b006c20b80030c3618645ad8b5916c60ee421f859d16be158c00e8b490262131c5a3401d8c36314410e800f0cae13442628403168e1cc48248c151db203e464981811695006e009937100ce186c242826f1db9000e0018bc5002b0164007861b0cae0874137904307e611bc07c4003801e186c30c8bb916aa2f342d2859d085e158c5e380150492000a00ac00f1772037c45d8f8f179d003e00d8015001e180c038848919563d7c0138f7e8037008400780130c36186400e85a116c603ac9d3807717ae006c2088bdb08322f840a98bcc803b00740124029813a212a012c021001e45ac5b180eb26490086012800f01e612142548025001e4dc430c8013261e00845f084ef265e03cc00a802b005d009600780130c36194c30c865726e2018c1f6846f16d22f6c5e6841d17c213bc28b852102962f8c5c7936d00d5008620f8bd6803f00e401b8b94803b4dc4007c00f002b00540438025010634bc879400f808e003c30d86050c06186416282c91985005e30d8619046a2f641078b131639003e007801d0076007c01f8017004200a43028657253e24440c683950c06194c46d93550ce62f4412081af0366010200ec03b003e00fc20b86050c06194c0148bdb002e09f40188911003a07242b1858d12b64bdc01681e1176a236c339851317a206bc2308b8317ba095c378930c8063007c01482e5002e00fc01882410bde45aa018c01f00520b9400b803f0c0a180c329858d006636b4051402f8c06194c01a82ee803f105c3298657001e007c1888017179a00bc018815302a2052c09f8b63171e03bc035402f8c0a195c024401f801e181432b8055005e007c024d29f05dd00be30d8653093a076c24d9089013a307428581af005e061c48b4047993e015201fc00b007e194c30c80f300520b9402380d300aa0724274833b09e1011e301809480832e045c18bab1ed60af49b3401d8c06194c478801c807f003c01dc7091ebe180c32980d3006b0b1c5fe4021819e02fc06886050cae01c4010403181b22f8200cc0ab003100a630d861910cd00864d885c0802700840098028804300842e889c7007600a401085d10caa44a42e580310c6e242401f8007006900fe5728211088a299a01dc0210ba21954894896a80630284014c00b00aa001c570401786822f32005c055006243d400b800b00d21e44349867b193e4b6465a400b8062002c87a8017007603641c8867b2252001c31b80290042074401f85a500823a7c7de83ed008e3d645b287e9113a4f2417d814b028e1cfa023c67b00760e4400389ab00ba0e94068850d15b5010687a81d10cf644a4010802917c20f1c0a5815307da4f245b18bd70fd2106c3318bda802f005c018800b21ea19ec02080cb084244a431b80470b364ee2023c0410b9e001c64f849d01a217b41318aa4807f43d420b867b225200a401f8bcd1cce3a7c1f680470a2e3eca023c67b03a20e4420b800700ba458c3f48663198e) (q (ReplayFast.packedGroup 4 0x2b22007c0010cf6001453d8e9f131627bc314800f15621ddc5448b2d24c62cc2007c2df06d64e6c99691f507322cc41298b2d0e4230ec708400580020014418888516590016005892700120152001c44516610006008800102a6001426280030002110c5f040058006000422180110002194c32b814700d5000e000800f0cae00144db8002800b3af400040038002331c0008011028e054c009800b031600540028003098a2e62002c00f16da2dc41428004802b186446a4013802205340004011800200442218bcc8023186c30c88ae8007186c30c800b1095000600e8001087e2d8c00180208003000400e849b00a900060018001004a2e62000c01f0006003c0008011001e00b45c940118496091c5d0400180060074009801f002e006c0108437002a105c00081f50d9a004400c86990e562e2406e8bc7178a40f467a847f179619b45e74019801e1b7c5c3824b17090046078888280030b4421b8417001e195c15280010d3200ac20b86df001e186c30c865704962e1c0d3884b00320042000c437082e1cac0118001175e2ec467a83b91766100423f866d176d008e20b8b97172a0ee467a8401173611fc3368b9e80031cac02f8417001e07941258bbd17760ee4613800109a203d4a028b7c8037007c00e8003001e006a00bc01f003a) (ReplayFast.packedGroup 1 0xaa001c02a800900162bec02a80010cf6001453d8e9f131645c458889ef001a003c5238011165a010c001401187ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31299 : (runProg 6 (evenMask 217) (s31299,get4 s31299 0) p31299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h46 h52 h56 h64 h76 h84 h90 h94 h104 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4308 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5410 u90 90),Z864,Z864⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7603 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4598 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5568 u48 48),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z6847 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3303 126),Z7814,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4983 u14 14) u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5734 u38 38) u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6992 u28 28),Z2401,Z2401⟩,Z3566⟩,⟨⟨Z683,(R Z5283 u107 107),Z683,Z683⟩,⟨(R u127 Z1588 127),(R Z6226 u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2651,Z7275,Z2651,Z2651⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4379 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5449,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6773,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3021 57),Z7674,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R Z4658 u48 48),Z294,Z294⟩,⟨Z1121,(R Z5604 u38 38),Z1121,Z1121⟩,⟨(R u104 Z2071 104),(R Z6879 u52 52),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3359⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5022 u14 14) u48 48) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1369,(R (R Z5817 u45 45) u48 48),Z1369,Z1369⟩,⟨(R u104 Z2498 104),Z7099,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3617⟩,⟨⟨(R u7 Z725 7),(R Z5315 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z6406,Z1640,Z1640⟩,⟨(R Z2716 u84 84),Z7428,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4447,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z5482 u45 45),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1862 104),Z6798,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3102,Z7717,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4921 u14 14) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5654 u38 38) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6899 u52 52),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3425⟩,⟨⟨(R u76 Z583 76),(R Z5202 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z5858,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2551 121),Z7155,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3668⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R Z5347 u90 90),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R u1 Z1675 1),(R Z6526 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2766 u125 125),Z7494,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z5521 u38 38),Z1051,Z1051⟩,⟨Z1923,Z6823,Z1923,Z1923⟩,⟨(R u127 Z3245 127),(R Z7755 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5685 u45 45),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2250,Z6955,Z2250,Z2250⟩,Z3509⟩,⟨⟨Z599,(R Z5239 u45 45),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z6018,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2612,Z7223,Z2612,Z2612⟩,Z3786⟩,⟨⟨Z811,(R (R (R Z5383 u48 48) u90 90) u107 107),Z811,Z811⟩,⟨Z1739,(R Z6694 u52 52),Z1739,Z1739⟩,⟨(R u56 Z2832 56),(R Z7568 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4334 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z876 20),Z5425,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1794,Z6744,Z1794,Z1794⟩,⟨(R u121 Z2953 121),Z7614,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5587 u38 38),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6853,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3321,(R Z7838 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4991 u14 14) u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5789 u45 45) u48 48) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),(R (R Z6999 u28 28) u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3579⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5288 u45 45),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u127 Z1592 127),(R Z6310 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2661,Z7337,Z2661,Z2661⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4394 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R (R Z5456 u38 38) u45 45),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1847,Z6782,Z1847,Z1847⟩,⟨(R u57 Z3034 57),(R Z7693 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z298,(R Z4668 u48 48),Z298,Z298⟩,⟨(R Z1127 u94 94),(R (R Z5625 u45 45) u48 48),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u104 Z2079 104) u120 120),Z6886,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,Z3376⟩,⟨⟨Z531,(R (R Z5036 u14 14) u48 48),Z531,Z531⟩,⟨Z1378,(R Z5823 u45 45),Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z7120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R u71 Z740 71),(R Z5321 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1651,Z6434,Z1651,Z1651⟩,⟨Z2735,(R Z7442 u52 52),Z2735,Z2735⟩,(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4471 u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z976 20),(R Z5488 u48 48),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,(R Z6804 u52 52),Z1871,Z1871⟩,⟨Z3118,(R Z7732 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4926 u14 14) u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5658 u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6915 u52 52),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3441⟩,⟨⟨(R u76 Z587 76),(R Z5213 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5962,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7168 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3724⟩,⟨⟨(R u76 Z790 76),(R (R Z5354 u90 90) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),(R Z6554 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z7508,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4530 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z5526,Z1058,Z1058⟩,⟨Z1957,Z6832,Z1957,Z1957⟩,⟨(R u127 Z3255 127),(R Z7765 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4955 u14 14) u38 38),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1229 u84 84),Z5696,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2286 76),Z6964,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3519⟩,⟨⟨Z629,Z5245,Z629,Z629⟩,⟨Z1553,(R Z6094 u52 52),Z1553,Z1553⟩,⟨(R Z2634 u52 52),Z7240,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨(R u1 Z825 1),(R (R Z5391 u45 45) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨Z2863,Z7582,Z2863,Z2863⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z880 20),(R Z5436 u48 48),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1815 u107 107),Z6751,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7632 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4631 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,Z5592,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6860,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3333⟩,⟨⟨Z440,(R Z4996 u14 14),Z440,Z440⟩,⟨Z1341,(R (R Z5794 u45 45) u107 107),Z1341,Z1341⟩,⟨(R u127 Z2441 127),(R Z7032 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R Z5294 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),Z6350,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2665,Z7398,Z2665,Z2665⟩,Z3862⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨Z943,(R Z5460 u38 38),Z943,Z943⟩,⟨(R u104 Z1851 104),Z6786,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7703 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4679,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5630 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6890,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3384⟩,⟨⟨(R u76 Z575 76),(R Z5043 u14 14),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1385,(R Z5833 u45 45),Z1385,Z1385⟩,⟨(R u121 Z2535 121),(R Z7133 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u71 Z748 71),(R Z5328 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u94 94),Z6466,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7454,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4079 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4486 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5495,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1900,Z6809,Z1900,Z1900⟩,⟨Z3123,(R Z7744 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z332 71),(R Z4932 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R Z5674 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,Z3469⟩,⟨⟨(R u76 Z591 76),Z5218,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5978,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2598,Z7191,Z2598,Z2598⟩,Z3756⟩,⟨⟨(R u76 Z797 76),(R Z5359 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z6594 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z7515,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4539 u38 38),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1067,(R Z5538 u38 38),Z1067,Z1067⟩,⟨(R u104 Z1966 104),(R Z6837 u52 52),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7773,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4960 u14 14),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5718 u38 38) u48 48) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,Z3525⟩,⟨⟨Z641,(R Z5251 u48 48),Z641,Z641⟩,⟨(R Z1579 u63 63),Z6126,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2642,(R Z7246 u52 52),Z2642,Z2642⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R (R Z5397 u48 48) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R Z6721 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2869 127),(R Z7588 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R Z5445 u107 107),Z909,Z909⟩,⟨Z1820,Z6757,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z290,(R Z4644 u45 45),Z290,Z290⟩,⟨Z1112,(R (R Z5600 u38 38) u45 45),Z1112,Z1112⟩,⟨(R u104 Z2058 104),Z6866,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3351⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5005 u14 14) u38 38) u48 48),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1361,(R (R Z5800 u48 48) u107 107),Z1361,Z1361⟩,⟨Z2487,Z7084,Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6386,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2706,(R Z7413 u28 28),Z2706,Z2706⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R Z5476 u107 107),Z961,Z961⟩,⟨(R u104 Z1857 104),(R Z6791 u52 52),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7711,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5636 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u76 Z579 76),(R Z5195 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1390,(R Z5843 u48 48),Z1390,Z1390⟩,⟨(R u121 Z2544 121),Z7148,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5343 u90 90) u107 107),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u1 Z1663 1),(R Z6494 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2757,(R Z7472 u52 52),Z2757,Z2757⟩,(R (R Z4096 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5509,Z1046,Z1046⟩,⟨Z1914,Z6814,Z1914,Z1914⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7748 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4939 u14 14) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1187 20),(R (R Z5680 u45 45) u48 48),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2213,Z6940,Z2213,Z2213⟩,Z3500⟩,⟨⟨(R u76 Z595 76),Z5229,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1484,Z5998,Z1484,Z1484⟩,⟨Z2607,Z7216,Z2607,Z2607⟩,Z3778⟩,⟨⟨(R u76 Z802 76),(R (R Z5368 u38 38) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u42 Z1714 42),Z6638,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2825,(R Z7527 u28 28),Z2825,Z2825⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨Z194,(R (R Z4592 u45 45) u107 107),Z194,Z194⟩,⟨Z1074,(R Z5560 u45 45),Z1074,Z1074⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7793,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4972 u14 14) u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5728 u38 38) u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6986,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3531⟩,⟨⟨Z649,(R Z5264 u38 38),Z649,Z649⟩,⟨(R u127 Z1583 127),(R Z6162 u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2646,(R Z7253 u28 28),Z2646,Z2646⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R Z5403 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z6727,Z1767,Z1767⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7593 u28 28),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z866 20),(R Z5413 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1789,(R Z6738 u28 28),Z1789,Z1789⟩,⟨(R u121 Z2949 121),Z7605,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5570 u48 48),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6848,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3306 126),(R Z7821 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4984 u14 14) u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5736 u38 38) u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6993 u28 28),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3568⟩,⟨⟨Z689,(R (R Z5285 u45 45) u48 48),Z689,Z689⟩,⟨(R u127 Z1589 127),(R Z6286 u52 52),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2656,(R Z7288 u52 52),Z2656,Z2656⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4380 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z5450,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6779,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z3022 57),(R Z7683 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R Z4659 u48 48),Z295,Z295⟩,⟨(R Z1123 u94 94),(R (R Z5617 u45 45) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2074 104),(R Z6881 u52 52),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3372⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,(R (R Z5818 u45 45) u48 48),Z1372,Z1372⟩,⟨(R u104 Z2500 104),Z7100,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3619⟩,⟨⟨(R u71 Z733 71),(R (R Z5318 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R Z6410 u28 28),Z1642,Z1642⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7434 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4450,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5483 u45 45),Z969,Z969⟩,⟨(R u104 Z1863 104),Z6799,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3114,Z7719,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z325 71),(R Z4922 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5655 u38 38) u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6900,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3427⟩,⟨⟨(R u76 Z584 76),(R Z5203 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,Z5864,Z1427,Z1427⟩,⟨Z2560,(R Z7156 u52 52),Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u76 Z785 76),(R Z5348 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),Z6530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2767 u125 125),Z7495,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4518 u38 38) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R Z5523 u107 107),Z1053,Z1053⟩,⟨(R u104 Z1951 104),(R Z6829 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3246 127),(R (R Z7757 u28 28) u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4946 u14 14) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1202 56),(R Z5687 u48 48),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u42 Z2256 42),(R Z6957 u52 52),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3512⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5240 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6022 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2613,Z7224,Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R (R Z5384 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z6702 u52 52),Z1741,Z1741⟩,⟨Z2838,(R Z7578 u28 28),Z2838,Z2838⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4335 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),Z5427,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1797,Z6745,Z1797,Z1797⟩,⟨(R u121 Z2955 121),(R Z7616 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4624 u45 45) u48 48),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5589 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3323,(R Z7851 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4993 u14 14) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5790 u45 45) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2431,(R Z7000 u28 28),Z2431,Z2431⟩,Z3589⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5290 u45 45),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u127 Z1594 127),Z6318,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2662,Z7349,Z2662,Z2662⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4399,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z921 20),(R (R Z5457 u38 38) u48 48),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1848,(R Z6783 u28 28),Z1848,Z1848⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7694 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4674,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z5626 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6887,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,Z3378⟩,⟨⟨(R Z545 u107 107),(R (R Z5037 u14 14) u48 48),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5824 u45 45),Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z7121,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R Z5323 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,(R Z6442 u52 52),Z1652,Z1652⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7445 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4478 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),(R Z5489 u48 48),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6806,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3119,(R Z7737 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4929 u14 14) u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5661 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2191,Z6918,Z2191,Z2191⟩,Z3443⟩,⟨⟨(R u76 Z588 76),(R Z5214 u45 45),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7169,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3729⟩,⟨⟨(R u76 Z791 76),(R (R Z5355 u45 45) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),(R Z6558 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R Z7510 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4531 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5530,Z1060,Z1060⟩,⟨Z1960,Z6833,Z1960,Z1960⟩,⟨(R u127 Z3256 127),(R (R Z7766 u28 28) u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4957 u14 14) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5700,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6965,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3521⟩,⟨⟨Z631,(R Z5247 u38 38),Z631,Z631⟩,⟨Z1554,Z6102,Z1554,Z1554⟩,⟨(R Z2635 u52 52),Z7241,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R u1 Z827 1),(R (R Z5392 u45 45) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,Z6718,Z1757,Z1757⟩,⟨(R u127 Z2865 127),Z7584,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4270 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5437,Z882,Z882⟩,⟨(R Z1816 u107 107),Z6753,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2962 121),Z7636,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4635 u45 45),Z287,Z287⟩,⟨Z1106,Z5593,Z1106,Z1106⟩,⟨(R u71 Z2022 71),(R Z6861 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4998 u14 14),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1353,(R (R Z5796 u48 48) u107 107),Z1353,Z1353⟩,⟨(R u127 Z2443 127),Z7045,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R Z5296 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z6358,Z1600,Z1600⟩,⟨Z2694,Z7400,Z2694,Z2694⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4423,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5473 u45 45) u107 107),Z954,Z954⟩,⟨Z1854,Z6787,Z1854,Z1854⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7705,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4686,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5632 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6891 u28 28),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3385⟩,⟨⟨(R u76 Z576 76),(R Z5049 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1386,(R Z5838 u48 48),Z1386,Z1386⟩,⟨(R u121 Z2538 121),Z7141,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩,⟨⟨(R u71 Z749 71),(R (R Z5333 u48 48) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1656 u94 94),Z6482,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2748,Z7457,Z2748,Z2748⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4488 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5499,Z1023,Z1023⟩,⟨Z1902,Z6810,Z1902,Z1902⟩,⟨(R u126 Z3200 126),(R Z7745 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4933 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5675 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z6926,Z2204,Z2204⟩,Z3470⟩,⟨⟨(R u76 Z592 76),Z5223,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5986,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2599,Z7195,Z2599,Z2599⟩,Z3757⟩,⟨⟨Z798,(R (R (R Z5364 u38 38) u90 90) u107 107),Z798,Z798⟩,⟨(R u65 Z1704 65),Z6602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z7516,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4222 u45 45)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4546 u38 38),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R (R Z5551 u45 45) u107 107),Z1070,Z1070⟩,⟨(R Z1975 u110 110),Z6838,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7775,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4962 u14 14),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1235,Z1235⟩,⟨Z2334,Z6978,Z2334,Z2334⟩,Z3527⟩,⟨⟨Z644,Z5256,Z644,Z644⟩,⟨Z1580,Z6138,Z1580,Z1580⟩,⟨Z2643,Z7247,Z2643,Z2643⟩,Z3826⟩,⟨⟨(R u65 Z847 65),(R (R Z5398 u48 48) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u106 106),Z6723,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2874 u120 120),(R Z7589 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4283 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4374,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5446 u45 45),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z6760,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7650 u28 28) u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z291,(R Z4650 u48 48),Z291,Z291⟩,⟨Z1114,(R (R Z5601 u38 38) u48 48),Z1114,Z1114⟩,⟨(R u104 Z2061 104),(R Z6867 u52 52),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3352⟩,⟨⟨Z493,(R (R Z5006 u14 14) u38 38),Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5802 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2488 104),Z7092,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3614⟩,⟨⟨(R u7 Z720 7),Z5303,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6390,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2713 u120 120),Z7415,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4435 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5477 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1858,Z6794,Z1858,Z1858⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7712,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4703,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5639,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6895,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3413⟩,⟨⟨(R u76 Z580 76),(R (R Z5199 u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,(R Z5845 u48 48),Z1391,Z1391⟩,⟨(R u121 Z2547 121),Z7149,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5344 u45 45) u90 90),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u1 Z1666 1),Z6502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,(R Z7484 u52 52),Z2758,Z2758⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨Z87,Z4494,Z87,Z87⟩,⟨Z1047,(R Z5510 u38 38),Z1047,Z1047⟩,⟨Z1919,(R Z6816 u52 52),Z1919,Z1919⟩,⟨(R u127 Z3242 127),(R Z7750 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4940 u14 14) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1193 20),(R Z5681 u45 45),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,Z6947,Z2242,Z2242⟩,Z3501⟩,⟨⟨(R u76 Z596 76),Z5231,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨Z2608,(R Z7217 u28 28),Z2608,Z2608⟩,Z3780⟩,⟨⟨(R u76 Z803 76),(R (R Z5369 u38 38) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u42 Z1720 42),(R Z6646 u52 52),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u56 Z2826 56),(R (R Z7529 u28 28) u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4594 u48 48) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z5564 u45 45),Z1075,Z1075⟩,⟨(R u7 Z1993 7),(R Z6844 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7801 u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4979 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5730 u38 38) u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6988,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3534⟩,⟨⟨Z651,(R (R Z5277 u45 45) u107 107),Z651,Z651⟩,⟨Z1584,Z6182,Z1584,Z1584⟩,⟨Z2647,(R (R Z7255 u28 28) u52 52),Z2647,Z2647⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5404 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6728,Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z7594 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4298 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z5423 u45 45),Z873,Z873⟩,⟨Z1790,Z6740,Z1790,Z1790⟩,⟨(R u121 Z2951 121),Z7608,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6849,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3317,(R Z7828 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4985 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5741 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z6994 u28 28),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3570⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5286 u45 45),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1590,Z6294,Z1590,Z1590⟩,⟨Z2658,(R Z7290 u52 52),Z2658,Z2658⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4387 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5452,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z6780,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3032 57),(R Z7689 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z296,(R Z4660 u48 48),Z296,Z296⟩,⟨(R Z1124 u94 94),(R (R Z5618 u48 48) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6884,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,Z3373⟩,⟨⟨Z519,(R (R Z5030 u14 14) u45 45),Z519,Z519⟩,⟨Z1375,(R (R Z5819 u45 45) u48 48),Z1375,Z1375⟩,⟨(R Z2503 u110 110),Z7104,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3620⟩,⟨⟨(R u71 Z736 71),(R (R Z5319 u45 45) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z6418,Z1649,Z1649⟩,⟨(R (R Z2718 u84 84) u120 120),Z7436,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4054 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z971 20),(R Z5484 u45 45),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1864,Z6800,Z1864,Z1864⟩,⟨Z3115,Z7727,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z326 71),(R Z4924 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5656 u38 38) u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6904,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3428⟩,⟨⟨(R u76 Z585 76),(R Z5206 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z5954,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7157,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z787,(R Z5350 u90 90),Z787,Z787⟩,⟨(R u65 Z1692 65),(R Z6538 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2769 u125 125),Z7497,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4523 u38 38) u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5524 u45 45),Z1054,Z1054⟩,⟨(R u104 Z1953 104),Z6830,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3247 127),(R Z7763 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4950 u14 14) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5689 u48 48),Z1210,Z1210⟩,⟨(R (R Z2267 u12 12) u48 48),Z6959,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3515⟩,⟨⟨(R Z625 u45 45),Z5241,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6030,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2625,(R Z7225 u52 52),Z2625,Z2625⟩,Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z5386 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z6710 u52 52),Z1744,Z1744⟩,⟨(R Z2851 u63 63),Z7580,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4342 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z878 20),(R Z5432 u38 38),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1813 u107 107),(R Z6746 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2956 121),Z7627,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4627 u45 45),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5590 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3324⟩,⟨⟨(R u65 Z431 65),(R (R Z4994 u14 14) u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5791 u45 45) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u127 Z2435 127),Z7006,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3591⟩,⟨⟨Z705,(R Z5292 u48 48),Z705,Z705⟩,⟨(R u127 Z1595 127),Z6322,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2663,(R (R Z7360 u28 28) u52 52),Z2663,Z2663⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4407,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z5458 u38 38),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1849 104),Z6784,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3046 121),(R (R Z7695 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4675,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5627 u45 45),Z1129,Z1129⟩,⟨(R (R u104 Z2081 104) u120 120),Z6888,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,Z3380⟩,⟨⟨(R u76 Z573 76),(R (R Z5038 u14 14) u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R Z5826 u45 45),Z1381,Z1381⟩,⟨(R u57 Z2518 57),(R Z7126 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z5325 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u94 94),Z6446,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4064 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4480 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5490 u48 48),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1897 u45 45),Z6807,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3120,(R (R Z7739 u28 28) u52 52),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4930 u14 14) u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5672 u45 45) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,Z3446⟩,⟨⟨(R u76 Z589 76),(R Z5215 u48 48),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1461,Z5970,Z1461,Z1461⟩,⟨Z2590,(R Z7170 u52 52),Z2590,Z2590⟩,Z3752⟩,⟨⟨(R u76 Z795 76),(R (R Z5356 u48 48) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R (R Z6562 u28 28) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2806 126),(R Z7512 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4534 u38 38),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R (R Z5534 u38 38) u45 45),Z1062,Z1062⟩,⟨(R u104 Z1962 104),Z6835,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3257 127),(R (R Z7768 u28 28) u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4958 u14 14) u45 45),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5703,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),Z6968,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3522⟩,⟨⟨Z632,(R Z5249 u107 107),Z632,Z632⟩,⟨Z1574,Z6114,Z1574,Z1574⟩,⟨(R Z2637 u52 52),Z7244,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3822⟩,⟨⟨(R u65 Z840 65),(R (R Z5393 u45 45) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u106 106),Z6719,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2866 127),(R Z7586 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,Z5439,Z884,Z884⟩,⟨(R Z1817 u107 107),(R Z6754 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),Z7639,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4642 u45 45),Z288,Z288⟩,⟨Z1108,Z5596,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6863,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨(R u76 Z467 76),(R Z5000 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,(R (R Z5797 u48 48) u107 107),Z1355,Z1355⟩,⟨(R Z2449 u107 107),(R Z7051 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),Z5298,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z6370,Z1606,Z1606⟩,⟨Z2695,Z7404,Z2695,Z2695⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4426 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z956,(R (R Z5474 u48 48) u107 107),Z956,Z956⟩,⟨(R u104 Z1855 104),Z6789,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z3059 121),Z7708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5633 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6892,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3386⟩,⟨⟨(R u76 Z577 76),(R Z5193 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1388,(R Z5839 u48 48),Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z7144,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u71 Z751 71),(R Z5340 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u94 94),(R Z6486 u52 52),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2749,(R Z7466 u52 52),Z2749,Z2749⟩,(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5501,Z1032,Z1032⟩,⟨Z1903,Z6811,Z1903,Z1903⟩,⟨(R u126 Z3201 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z334,(R Z4935 u14 14),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5676 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z6936 u28 28),Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u76 Z593 76),(R Z5227 u45 45),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5990 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,(R Z7200 u52 52),Z2602,Z2602⟩,Z3775⟩,⟨⟨Z799,(R (R (R Z5365 u38 38) u45 45) u90 90),Z799,Z799⟩,⟨Z1706,Z6614,Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z7518,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4548 u38 38),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1072,(R (R Z5552 u48 48) u107 107),Z1072,Z1072⟩,⟨Z1977,(R Z6839 u28 28),Z1977,Z1977⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7780 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z387,(R (R Z4968 u14 14) u38 38),Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5726 u38 38) u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z6980 u52 52),Z2336,Z2336⟩,Z3528⟩,⟨⟨Z646,(R (R Z5260 u38 38) u45 45),Z646,Z646⟩,⟨Z1581,Z6142,Z1581,Z1581⟩,⟨Z2644,(R Z7249 u28 28),Z2644,Z2644⟩,Z3827⟩,⟨⟨(R u65 Z849 65),(R (R Z5399 u48 48) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z6724,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z7590 u28 28),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5447 u48 48),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z6761,Z1827,Z1827⟩,⟨Z3018,Z7661,Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4654 u48 48),Z292,Z292⟩,⟨Z1115,(R Z5602 u38 38),Z1115,Z1115⟩,⟨(R u104 Z2067 104),Z6870,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3353⟩,⟨⟨(R Z514 u12 12),(R (R Z5008 u14 14) u38 38),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5805 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2489 104),Z7096,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3615⟩,⟨⟨(R u7 Z722 7),Z5305,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6394 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7416,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3899 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4439 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5479 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,Z6795,Z1860,Z1860⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7714,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4704,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5645,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6897,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,Z3422⟩,⟨⟨(R u76 Z581 76),(R (R Z5200 u45 45) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1392,(R Z5848 u48 48),Z1392,Z1392⟩,⟨(R u121 Z2548 121),(R Z7150 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),(R (R Z5345 u48 48) u90 90),(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨(R u1 Z1672 1),Z6506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,Z7490,Z2761,Z2761⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨Z88,Z4498,Z88,Z88⟩,⟨Z1049,(R Z5513 u45 45),Z1049,Z1049⟩,⟨Z1920,Z6818,Z1920,Z1920⟩,⟨(R u127 Z3243 127),(R Z7751 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5682 u45 45),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u42 Z2244 42),Z6948,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3503⟩,⟨⟨(R u76 Z597 76),(R Z5236 u38 38),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨Z2610,Z7219,Z2610,Z2610⟩,Z3783⟩,⟨⟨Z804,(R (R Z5371 u38 38) u90 90),Z804,Z804⟩,⟨(R u42 Z1726 42),(R Z6666 u52 52),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u56 Z2828 56),Z7548,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4234⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4595 u48 48) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5566 u48 48),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z6845 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7806 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4980 u14 14) u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5732 u38 38) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6989,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z679,(R (R Z5278 u48 48) u107 107),Z679,Z679⟩,⟨Z1585,Z6190,Z1585,Z1585⟩,⟨Z2648,Z7268,Z2648,Z2648⟩,Z3832⟩,⟨⟨(R u65 Z856 65),(R Z5406 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6731,Z1773,Z1773⟩,⟨(R u57 Z2941 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4300 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z5424 u48 48),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1791,Z6741,Z1791,Z1791⟩,⟨(R u121 Z2952 121),Z7609,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4604 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5582,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6850,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3319,Z7829,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4986 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5745 u38 38),Z1296,Z1296⟩,⟨Z2429,(R Z6997 u28 28),Z2429,Z2429⟩,Z3572⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5287 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1591,Z6306,Z1591,Z1591⟩,⟨Z2660,(R Z7322 u28 28),Z2660,Z2660⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4391 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5455 u38 38) u107 107),Z917,Z917⟩,⟨Z1846,Z6781,Z1846,Z1846⟩,⟨(R u57 Z3033 57),(R Z7690 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z297,(R Z4666 u48 48),Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z5619 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2078 104),Z6885,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3375⟩,⟨⟨(R u76 Z522 76),(R (R Z5034 u14 14) u45 45),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1376,(R (R Z5821 u45 45) u48 48),Z1376,Z1376⟩,⟨Z2507,Z7112,Z2507,Z2507⟩,Z3633⟩,⟨⟨(R u71 Z739 71),(R (R Z5320 u48 48) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,Z6422,Z1650,Z1650⟩,⟨Z2719,Z7437,Z2719,Z2719⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R Z5486 u45 45),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1868,Z6802,Z1868,Z1868⟩,⟨Z3117,(R Z7728 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R Z4925 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5657 u38 38),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2151 42),Z6906,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3430⟩,⟨⟨(R u76 Z586 76),(R Z5211 u38 38),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5958,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7162,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3719⟩,⟨⟨Z788,(R (R Z5352 u38 38) u90 90),Z788,Z788⟩,⟨(R u65 Z1694 65),(R Z6542 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u125 125),(R Z7499 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4524 u38 38) u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z5525 u48 48),Z1056,Z1056⟩,⟨(R u104 Z1954 104),Z6831,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3254 127),(R (R Z7764 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4954 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5691 u48 48),Z1222,Z1222⟩,⟨Z2285,(R Z6961 u28 28),Z2285,Z2285⟩,Z3517⟩,⟨⟨Z628,Z5243,Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),Z6086,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2632,(R Z7238 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,Z6713,Z1750,Z1750⟩,⟨(R u127 Z2862 127),Z7581,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4346,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R Z5435 u45 45),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1814,Z6750,Z1814,Z1814⟩,⟨(R u121 Z2957 121),(R Z7628 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4628 u45 45),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1103,(R Z5591 u48 48),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6859,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨Z436,(R (R Z4995 u14 14) u48 48),Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5792 u45 45) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2437 127),Z7023,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3593⟩,⟨⟨(R u7 Z707 7),(R Z5293 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R Z6342 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2664,Z7366,Z2664,Z2664⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4414,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R Z5459 u38 38),Z928,Z928⟩,⟨(R u104 Z1850 104),Z6785,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z3048 121),(R Z7696 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4678,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5628 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6889,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3382⟩,⟨⟨(R u76 Z574 76),(R (R Z5040 u14 14) u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1384,(R Z5830 u45 45),Z1384,Z1384⟩,⟨(R u57 Z2521 57),(R Z7130 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R Z5327 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1654 u94 94),Z6462,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7451 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4071 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4482 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5492 u48 48),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1899,(R Z6808 u28 28),Z1899,Z1899⟩,⟨Z3121,(R Z7741 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z331 71),(R Z4931 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5673 u48 48) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,Z3447⟩,⟨⟨(R u76 Z590 76),Z5216,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5974,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2596,Z7189,Z2596,Z2596⟩,Z3754⟩,⟨⟨(R u76 Z796 76),(R Z5357 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R Z6566 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),Z7514,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4211 u38 38)⟩⟩,⟨⟨⟨Z141,(R Z4535 u38 38),Z141,Z141⟩,⟨Z1064,(R (R Z5535 u38 38) u48 48),Z1064,Z1064⟩,⟨(R u104 Z1963 104),Z6836,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7772,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4959 u14 14) u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5717 u38 38) u45 45) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6972 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3524⟩,⟨⟨Z635,(R Z5250 u45 45),Z635,Z635⟩,⟨(R Z1578 u63 63),Z6118,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2640,Z7245,Z2640,Z2640⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R (R Z5395 u45 45) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z6720,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2868 127),Z7587,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5443 u38 38),Z897,Z897⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7641 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z289,(R Z4643 u45 45),Z289,Z289⟩,⟨Z1109,(R (R Z5599 u38 38) u107 107),Z1109,Z1109⟩,⟨(R u104 Z2057 104),Z6865,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3341⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5798 u48 48) u107 107),Z1358,Z1358⟩,⟨(R u104 Z2485 104),Z7064,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3611⟩,⟨⟨(R u7 Z716 7),Z5299,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6374,Z1614,Z1614⟩,⟨Z2700,Z7412,Z2700,Z2700⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4427 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5475 u107 107),Z958,Z958⟩,⟨(R u104 Z1856 104),Z6790,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3071,Z7709,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4695,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5634 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u76 Z578 76),(R Z5194 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,(R Z5841 u48 48),Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z7145,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨Z758,(R (R Z5341 u38 38) u90 90),Z758,Z758⟩,⟨Z1659,Z6490,Z1659,Z1659⟩,⟨Z2755,Z7467,Z2755,Z2755⟩,(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5504,Z1044,Z1044⟩,⟨Z1905,Z6812,Z1905,Z1905⟩,⟨(R u126 Z3204 126),(R Z7747 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4938 u14 14) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5678 u107 107),Z1182,Z1182⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,Z3472⟩,⟨⟨(R u76 Z594 76),(R Z5228 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1473 u61 61),Z5994,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2605,Z7204,Z2605,Z2605⟩,Z3776⟩,⟨⟨Z800,(R (R (R Z5366 u38 38) u48 48) u90 90),Z800,Z800⟩,⟨Z1712,(R Z6622 u52 52),Z1712,Z1712⟩,⟨(R Z2821 u120 120),(R Z7520 u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4226 u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4590 u45 45) u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1073,(R (R Z5559 u45 45) u48 48),Z1073,Z1073⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7792 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4971 u14 14) u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5727 u38 38) u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,(R Z6982 u28 28),Z2339,Z2339⟩,Z3530⟩,⟨⟨Z647,(R (R Z5261 u38 38) u48 48),Z647,Z647⟩,⟨Z1582,Z6158,Z1582,Z1582⟩,⟨Z2645,(R Z7250 u28 28),Z2645,Z2645⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R (R Z5401 u48 48) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7591 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5448,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R Z6762 u52 52),Z1833,Z1833⟩,⟨(R u57 Z3020 57),(R Z7671 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4655 u48 48),Z293,Z293⟩,⟨Z1118,(R Z5603 u38 38),Z1118,Z1118⟩,⟨(R u104 Z2069 104),Z6878,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3355⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5021 u14 14) u45 45) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5809 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 Z2497 104),(R Z7097 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3616⟩,⟨⟨(R u7 Z723 7),Z5308,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6398,Z1637,Z1637⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7421 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3931 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4442 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5481 u45 45) u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1861 104),(R Z6796 u28 28),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7716 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4714,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5648,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6898,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3424⟩,⟨⟨(R u76 Z582 76),(R (R Z5201 u48 48) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R u121 Z2550 121),Z7151,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3666⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5346 u90 90),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1674 1),Z6518,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2764,(R Z7491 u28 28),Z2764,Z2764⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4506,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R Z5514 u48 48),Z1050,Z1050⟩,⟨Z1921,Z6822,Z1921,Z1921⟩,⟨(R u127 Z3244 127),(R (R Z7752 u28 28) u52 52),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R Z5683 u45 45),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u42 Z2245 42),Z6953,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3505⟩,⟨⟨(R u76 Z598 76),(R Z5238 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1490,Z6014,Z1490,Z1490⟩,⟨Z2611,Z7220,Z2611,Z2611⟩,Z3784⟩,⟨⟨Z808,(R (R (R Z5382 u45 45) u90 90) u107 107),Z808,Z808⟩,⟨(R Z1735 u38 38),Z6690,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 Z2831 56),(R Z7562 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4596 u48 48) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5567 u48 48),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3302 126),(R Z7813 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4982 u14 14) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5733 u38 38) u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6990 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3564⟩,⟨⟨Z680,(R Z5279 u107 107),Z680,Z680⟩,⟨(R u127 Z1586 127),Z6218,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2649,(R Z7270 u52 52),Z2649,Z2649⟩,Z3833⟩,⟨⟨Z859,(R Z5408 u90 90),Z859,Z859⟩,⟨Z1787,Z6733,Z1787,Z1787⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4306 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31299 ok31299)
