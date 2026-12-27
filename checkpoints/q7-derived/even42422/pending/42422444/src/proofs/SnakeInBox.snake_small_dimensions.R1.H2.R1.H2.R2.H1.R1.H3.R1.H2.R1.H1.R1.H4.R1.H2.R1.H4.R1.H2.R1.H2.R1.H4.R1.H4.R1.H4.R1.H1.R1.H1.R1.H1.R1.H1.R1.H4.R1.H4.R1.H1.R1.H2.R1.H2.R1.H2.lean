import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s34023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 8486457122796149047324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505150531) (lf 693629113969360904) (lf 55530505150531) (lf 55530505150531)) (node (lf 1925227) (lf 999907981276201030) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 9329115176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6778331173) (lf 125352379449384) (lf 6778331173) (lf 6778331173)) (node (lf 129207314768067) (lf 8191291192222633558024) (lf 129207314768067) (lf 129207314768067)) (lf 974935)) (node (node (lf 5435957257) (lf 119856096297046) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 8486484158687564480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 7453205263087864905748) (lf 5839151171) (lf 5839151171)) (lf 3490077)) (node (node (lf 6715326495144419672198) (lf 7822338305145354944536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 20669939732) (lf 8634103159368411021388) (lf 20669939732) (lf 20669939732)) (node (lf 23623090208) (lf 891800691847757856) (lf 23623090208) (lf 23623090208)) (lf 3244369))) (node (node (node (lf 1597573) (lf 1026904287253135384) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 1053928082765594652) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 855774098280972296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 936857579513495620) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 80999653353768227677749252) (lf 100063611633675) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 900814491527741484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 972858892767887372) (lf 59928551661581) (lf 59928551661581)) (lf 3195139)) (node (node (lf 1543675923) (lf 119854821228555) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 918836586618650682) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295908500) (lf 999917874464931860) (lf 14295908500) (lf 14295908500)) (lf 3522861)) (node (node (lf 119307817394327) (lf 1053925883742339096) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322663) (lf 1035944470581657684) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007331) (lf 999900283352629284) (lf 15504007331) (lf 15504007331)) (lf 3539291))) (node (node (node (lf 4630585349) (lf 85770967367708) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 102260353220648) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 7674611221371986198536) (lf 40136939708425) (lf 40136939708425)) (lf 16040943847)) (node (node (lf 7527046280383705464964) (lf 109960223178824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26940786663433) (lf 8412697176895033917484) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 972865489837752332) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 1220629) (lf 128650914381835) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 8412634141893413404744) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 999917874599149590) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 8486276978811053899804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1414162721943142426) (lf 1053962167626055770) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 891817190964641830) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 319495) (lf 109960223064104) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 112158239719464) (lf 2886000675) (lf 2886000675)) (node (lf 118761216090248) (lf 891817188951375880) (lf 118761216090248) (lf 118761216090248)) (lf 811059)) (node (node (lf 1433739) (lf 112158239719435) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 900819989085880374) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 828744804740546580) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277077)) (node (node (lf 954848893111279762) (lf 83570937102360) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686289) (lf 1026930674257133640) (lf 11879686289) (lf 11879686289)) (node (lf 999919527894007962) (lf 999900282681540634) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439)) (node (node (lf 102815008776339) (lf 8633913981795782049820) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015575691422) (lf 7674512142180183867400) (lf 105015575691422) (lf 105015575691422)) (node (lf 1108012517094375590) (lf 118759067516976) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 9060401163) (lf 548869) (lf 548869)) (node (lf 86322065875085) (lf 1035913683047989276) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 8191047997842755108872) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930564976683) (lf 999910180299456586) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1138699) (lf 981879282806915083) (lf 1138699) (lf 1138699)) (node (lf 125905692565667) (lf 7379517379178834346028) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058123378647646346) (lf 5682263784414951669772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986667575)) (node (node (lf 9731940489) (lf 128651921014870) (lf 9731940489) (lf 9731940489)) (node (lf 59926403964941) (lf 1026920778652483638) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 972867689397911572) (lf 14698569923) (lf 14698569923)) (lf 3227943)) (node (node (lf 819742003734659206) (lf 918817894920978456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1396180759362289702) (lf 1053954471044661324) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6913040483) (lf 8191246169420499304480) (lf 6913040483) (lf 6913040483)) (lf 3424597))) (node (node (node (lf 1597575) (lf 83571944390680) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 918828887084204072) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 6272640657369000624136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 118761215098948) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017453136196747268) (lf 102263641784378) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617059360931) (lf 8486421102795223040044) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124497688531337228) (lf 6272586616372495335436) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3260675)) (node (node (lf 1812127763) (lf 1053967666190827620) (lf 1812127763) (lf 1812127763)) (node (lf 95119165653132) (lf 954865383637680186) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232641372183) (lf 972867689532129302) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 88520954912905) (lf 85767678656540) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 1053962166686400598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315693667) (lf 828755801064947750) (lf 7315693667) (lf 7315693667)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 1026906486276390940) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 102262634922024) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436416069) (lf 792708305771692040) (lf 5436416069) (lf 5436416069)) (lf 16040911023)) (node (node (lf 647185) (lf 1053952273028038728) (lf 647185) (lf 647185)) (node (lf 3288670245) (lf 8634103141776224976940) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 972870987395973132) (lf 7449731143) (lf 7449731143)) (lf 3260685)) (node (node (lf 5704491029) (lf 7379400274593406222360) (lf 5704491029) (lf 5704491029)) (node (lf 12819226791) (lf 8412670170690432434248) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 855771900465643546) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875)) (node (node (lf 1269787) (lf 7822239228152575868956) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1053968764695822438) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808365607) (lf 7453376409769309945894) (lf 61029808365607) (lf 61029808365607)) (lf 3309935))) (node (node (node (lf 1368199) (lf 116553870016523) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 1053958868151468072) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 999903580008464392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635)) (node (node (lf 1695879) (lf 981901276328181844) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 8412634131997808754742) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858317001) (lf 855768601528057876) (lf 114912858317001) (lf 114912858317001)) (lf 3277079)) (node (node (lf 1237015) (lf 7527091320773662916632) (lf 1237015) (lf 1237015)) (node (lf 483379) (lf 8412670172889455689804) (lf 483379) (lf 483379)) (node (lf 778327) (lf 828753601639006240) (lf 778327) (lf 778327)) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 8043681221830785957916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475229728) (lf 6124994647185017716744) (lf 21475229728) (lf 21475229728)) (node (lf 6913040457) (lf 111063426596938) (lf 6913040457) (lf 6913040457)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 702645114081869848) (lf 286739) (lf 286739)) (node (lf 87971467575436) (lf 8486484144393913319452) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926090784102505085681668) (lf 7305631303900850290696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535475754) (lf 130856380727406) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 614411) (lf 1035922481624170540) (lf 614411) (lf 614411)) (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 6272559594774731063308) (lf 59928820162635) (lf 59928820162635)) (lf 3113068)) (node (node (lf 10805715081) (lf 9329115222) (lf 10805715081) (lf 10805715081)) (node (lf 59926403915789) (lf 8043681238323460374586) (lf 59926403915789) (lf 59926403915789)) (node (lf 186922681647172) (lf 101165002424340) (lf 186922681647172) (lf 186922681647172)) (lf 3457321)) (node (node (lf 18143619768329) (lf 981868287690981400) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 116556286312532) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 828753601907441700) (lf 7181492323) (lf 7181492323)) (lf 3408215))) (node (node (node (lf 1335443) (lf 774704900767711243) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 94566053412904) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 747672309497905160) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13429720636300764741676) (lf 972891882009526342) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112710479126669) (lf 1035930175722176523) (lf 112710479126669) (lf 112710479126669)) (node (lf 819750800901554310) (lf 8043735273822407524396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114362968260748) (lf 7453178237092054122508) (lf 114362968260748) (lf 114362968260748)) (lf 3514795)) (node (node (lf 12013707411) (lf 125353654681700) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 102262635151418) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419007622332438) (lf 104465953898518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3424565)) (node (node (lf 119307280490633) (lf 85769960357916) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515702) (lf 125352379449430) (lf 1515702) (lf 1515702)) (node (lf 6778560549) (lf 104465954029606) (lf 6778560549) (lf 6778560549)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 1053928081825431563) (lf 11074084997) (lf 11074084997)) (node (lf 88521290514584) (lf 1026930672914726952) (lf 88521290514584) (lf 88521290514584)) (node (lf 119311039013063) (lf 8191147077034557440008) (lf 119311039013063) (lf 119311039013063)) (lf 1958065)) (node (node (lf 647215) (lf 954875280248963148) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1053936878858616876) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 101164465553420) (lf 14966989007) (lf 14966989007)) (lf 3211535)) (node (node (lf 117108257235091) (lf 8486204919017992585240) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 1026930672914841672) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 828752501724708890) (lf 122610245066955) (lf 122610245066955)) (lf 3440961)) (node (node (lf 85232590957988797898440714) (lf 8486322014807327686684) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816283967642) (lf 630578719186059272) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526567) (lf 972874287944171562) (lf 131407143526567) (lf 131407143526567)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082344) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013887651) (lf 126450683002920) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 118756383162376) (lf 113813212455107) (lf 113813212455107)) (lf 1728691)) (node (node (lf 7600842271574581133446) (lf 1035944469373550603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167022243) (lf 8412670160794827784246) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724066449) (lf 6051252713483388846100) (lf 114912724066449) (lf 114912724066449)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 837753099346460696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 1026932871938097228) (lf 3691405347) (lf 3691405347)) (node (lf 14967062734) (lf 104465953980448) (lf 14967062734) (lf 14967062734)) (lf 3244363)) (node (node (lf 8043618172539877081226) (lf 900805695434719260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 675614715459846152) (lf 5033730115) (lf 5033730115)) (node (lf 6912811049) (lf 130854635896942) (lf 6912811049) (lf 6912811049)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 954846692946640920) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 8634103132980131954716) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8191075019440519381000) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 118761216000080) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 837769590141796363) (lf 1663115) (lf 1663115)) (node (lf 1368103) (lf 837764096744439852) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 666609715228344332) (lf 59928551710733) (lf 59928551710733)) (lf 25636552798)) (node (node (lf 14027071633) (lf 1053962166686400523) (lf 14027071633) (lf 14027071633)) (node (lf 11068532859376786243596) (lf 918836584336949306) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 891794094777991188) (lf 119311307530389) (lf 119311307530389)) (lf 3309867)) (node (node (lf 101715094462613) (lf 981868289704280088) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 8486529211176512684116) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789635) (lf 972874287541518372) (lf 15369789635) (lf 15369789635)) (lf 3391835))) (node (node (node (lf 1089541) (lf 918820095219302428) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 1026920777309929512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 8191102041038283653128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 999917878088810570) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 102262634921995) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 954857687056285740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (lf 3211529)) (node (node (lf 14161207443) (lf 126451891093515) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 1026922977675739194) (lf 7449468967) (lf 7449468967)) (node (lf 14564360344) (lf 118760007712790) (lf 14564360344) (lf 14564360344)) (lf 3408183)) (node (node (lf 119309428072601) (lf 7527046286976412385308) (lf 119309428072601) (lf 119309428072601)) (node (lf 1531963) (lf 8634103167064992415834) (lf 1531963) (lf 1531963)) (node (lf 15369781412) (lf 936849888703545382) (lf 15369781412) (lf 15369781412)) (lf 3342697))) (node (node (node (lf 738671712145571973) (lf 85771236081692) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1335331) (lf 112155958018088) (lf 1335331) (lf 1335331)) (node (lf 118761216090310) (lf 909828288926007304) (lf 118761216090310) (lf 118761216090310)) (lf 974947)) (node (node (lf 1302673) (lf 981896878281670732) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 8043681236124437119030) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 999900281742016524) (lf 16040714443) (lf 16040714443)) (lf 3326223)) (node (node (lf 117108257235077) (lf 918817891967893528) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941055115281) (lf 8634058121173113978952) (lf 26941055115281) (lf 26941055115281)) (node (lf 122060489244874) (lf 104465953931290) (lf 122060489244874) (lf 122060489244874)) (lf 3547567)) (node (node (lf 120407194837147) (lf 837755298369716252) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 5903624711100845686792) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805189808295) (lf 104465954111536) (lf 135805189808295) (lf 135805189808295)) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 126453166161960) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020202019) (lf 1053962166686400552) (lf 3020202019) (lf 3020202019)) (node (lf 129206375243971) (lf 972886380290555912) (lf 129206375243971) (lf 129206375243971)) (lf 8121147495)) (node (node (lf 3288473613) (lf 116557293224020) (lf 3288473613) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 1026920777310191670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 828750302298767380) (lf 1728595) (lf 1728595)) (lf 3375389)) (node (node (lf 84023517546408279781031942) (lf 8412616101106624823320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 8412697194487219961932) (lf 12550824099) (lf 12550824099)) (node (lf 14966964382) (lf 936849888300892192) (lf 14966964382) (lf 14966964382)) (lf 3457357)) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8191029983444245594120) (lf 15235342531) (lf 15235342531)) (node (lf 8120770601) (lf 14497022020) (lf 8120770601) (lf 8120770601)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 1279039888305586188) (lf 8634031075386093895708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042021443) (lf 7305604282303086018568) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030211084363) (lf 1071965575314260038) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 900799099506311300) (lf 837764092583575563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6778363941) (lf 1053968763756265512) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 999917873659625480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974903)) (node (node (lf 3288604689) (lf 125353654517846) (lf 3288604689) (lf 3288604689)) (node (lf 59926672416811) (lf 8634058111277509328950) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 7674566191972782178324) (lf 14698586323) (lf 14698586323)) (lf 3522845)) (node (node (lf 711652314142883974) (lf 918817892639277080) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 169328146415636) (lf 1026932873280389196) (lf 169328146415636) (lf 169328146415636)) (node (lf 193520355377184) (lf 118757993775136) (lf 193520355377184) (lf 193520355377184)) (lf 3342673))) (node (node (node (lf 1138823) (lf 1035911484024225803) (lf 1138823) (lf 1138823)) (node (lf 6375596055) (lf 819749693805658152) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 7305649318299359805448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 118760543928388) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81000833945388945089052676) (lf 100064887242806) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120682653817520134) (lf 7822338316140471222316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 8191020978444014092300) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3219847)) (node (node (lf 1812111379) (lf 119856096542810) (lf 1812111379) (lf 1812111379)) (node (lf 96768634470564) (lf 8412670162993851039802) (lf 96768634470564) (lf 96768634470564)) (node (lf 14497259668) (lf 828750302432985110) (lf 14497259668) (lf 14497259668)) (lf 3178801)) (node (node (lf 101715094462601) (lf 900805692213231644) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 1053958869091172436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 118760007827492) (lf 15772442819) (lf 15772442819)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 981870490002604060) (lf 1409392645) (lf 1409392645)) (node (lf 270365) (lf 1026922976333217832) (lf 270365) (lf 270365)) (node (lf 5436416071) (lf 8191120055436793167880) (lf 5436416071) (lf 5436416071)) (lf 16040943823)) (node (node (lf 7527046286980976582794) (lf 981894678989979720) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288670247) (lf 8486484153190006341676) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 972867688861040652) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 5704425491) (lf 128652189565034) (lf 5704425491) (lf 5704425491)) (node (lf 11745452199) (lf 8633995070778330677320) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3440955)) (node (node (lf 7969822186296669536392) (lf 8633850931400998748188) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 8634112179761805312100) (lf 105015911276715) (lf 105015911276715)) (node (lf 7449927751) (lf 909831589474156582) (lf 7449927751) (lf 7449927751)) (lf 3342701))) (node (node (node (lf 581639) (lf 109960491499560) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 981901273039798312) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 909831587460890632) (lf 1663051) (lf 1663051)) (lf 679987)) (node (node (lf 1695883) (lf 112159515148364) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 7822338321638029361206) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 972859992816402452) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 954846693886673028) (lf 6862963498122637312024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318457409680) (lf 1035937873511891016) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 828752502127362080) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 120407194820755) (lf 837755300651417628) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 972858892499451912) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720617126) (lf 972886382974910512) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 9329115143) (lf 155659) (lf 155659)) (node (lf 88521223348365) (lf 1053928081825906716) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 828750301493461000) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801099) (lf 118761215950928) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 106507) (lf 1026915279751708683) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 7527091331768779194412) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 5903624713299868942348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781943)) (node (node (lf 10805715085) (lf 8053768199) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 1035927977907241014) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3260711)) (node (node (lf 1253401) (lf 8412670144302153367576) (lf 1253401) (lf 1253401)) (node (lf 1396180759362289686) (lf 981901273039814740) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7181475939) (lf 999917875270238240) (lf 7181475939) (lf 7181475939)) (lf 3490133))) (node (node (node (lf 1204363) (lf 83570936971275) (lf 1204363) (lf 1204363)) (node (lf 14966595743) (lf 1026915279751708712) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 6494001586253917896712) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693645) (lf 999913472794427460) (lf 7315693645) (lf 7315693645))) (node (node (lf 95117487743109) (lf 981886979388424203) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005338427555) (lf 8633995055385167888428) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (lf 3318163)) (node (node (lf 5570224147) (lf 1053967666459263076) (lf 5570224147) (lf 5570224147)) (node (lf 96768634421388) (lf 981886979388653626) (lf 96768634421388) (lf 96768634421388)) (node (lf 65426780905495) (lf 828753600967917590) (lf 65426780905495) (lf 65426780905495)) (lf 3326257)) (node (node (lf 101715631349909) (lf 1026906483658653724) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 119854821228630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930162520133) (lf 855777398829170726) (lf 59930162520133) (lf 59930162520133)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 918844280247222312) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535120437257) (lf 7305703361494888349704) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994831)) (node (node (lf 253963) (lf 109959216431111) (lf 253963) (lf 253963)) (node (lf 2751766537) (lf 1026915281094344748) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 8191120057635816423436) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 5704425477) (lf 7526974227183351070744) (lf 5704425477) (lf 5704425477)) (node (lf 16040452263) (lf 8486457146985404858440) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 7305631313796454940698) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 50031738724379) (lf 819740899860201500) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 5460866824533992112136) (lf 104466155454634) (lf 104466155454634)) (node (lf 65428391780423) (lf 8191246172719034187814) (lf 65428391780423) (lf 65428391780423)) (lf 3342703))) (node (node (node (lf 1630343) (lf 116557561364520) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 116556286296104) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 891787497708224520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603)) (node (node (lf 1433759) (lf 1026937272333533268) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 8486421108292781178934) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448525) (lf 7305604288900155785236) (lf 14027448525) (lf 14027448525)) (lf 3293463)) (node (node (lf 30238650343447) (lf 819738700836945944) (lf 30238650343447) (lf 30238650343447)) (node (lf 417827) (lf 8486457149184428113996) (lf 417827) (lf 417827)) (node (lf 778319) (lf 855775199403229216) (lf 778319) (lf 778319)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 8412616103305648078876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475229728) (lf 6272568599774962565128) (lf 21475229728) (lf 21475229728)) (node (lf 6913040425) (lf 114361961480272) (lf 6913040425) (lf 6913040425)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 83571943735320) (lf 548883) (lf 548883)) (node (lf 86321998758028) (lf 8634058096983858167836) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926681079912863791333380) (lf 7453205256490795139080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164705535279146) (lf 111063425695812) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155211) (lf 1053936880133685292) (lf 1155211) (lf 1155211)) (node (lf 125355399856260) (lf 8633895976193365557292) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (lf 7986864223)) (node (node (lf 11879456905) (lf 1026940568519524363) (lf 11879456905) (lf 11879456905)) (node (lf 11068262641749675245580) (lf 8412616119798322495546) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 186922681647124) (lf 936849887495585812) (lf 186922681647124) (lf 186922681647124)) (lf 3162411)) (node (node (lf 18143619751945) (lf 1026904284635775000) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 8412697198885266473044) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913024035) (lf 6494019616045590200356) (lf 6913024035) (lf 6913024035)) (lf 3424599))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 900819985864507432) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 7305658325498614562824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8191291226307494019142) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1035930178205564986) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035923583015338118) (lf 8412670155297269645356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972044) (lf 972862191302819852) (lf 13758972044) (lf 13758972044)) (lf 3547567)) (node (node (lf 14161191059) (lf 1053968763756265483) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 8412697184591615311930) (lf 7449485359) (lf 7449485359)) (node (lf 119311307448473) (lf 101165136642070) (lf 119311307448473) (lf 119311307448473)) (lf 3473717)) (node (node (lf 119309428007061) (lf 6715389547731715719196) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416630936) (lf 126451891093590) (lf 12416630936) (lf 12416630936)) (node (lf 59930162274341) (lf 101166210383910) (lf 59930162274341) (lf 59930162274341)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 1053928084040663068) (lf 10000375941) (lf 10000375941)) (node (lf 88521290514576) (lf 1035937872303685672) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455614601) (lf 104465953783816) (lf 114912455614601) (lf 114912455614601)) (lf 16040730801)) (node (node (lf 81605370723245044590002182) (lf 954875276826345483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58826892337187) (lf 8486340043499488362550) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 909828289194442764) (lf 16040730831) (lf 16040730831)) (lf 3244303)) (node (node (lf 117108525670547) (lf 8633778871607937433624) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719405) (lf 1035937872303800392) (lf 3288719405) (lf 3288719405)) (node (lf 122610245066907) (lf 738675005847797786) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 85232590957989897410068490) (lf 8633895967397272535068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 7453115184498247565320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 127008828350631) (lf 104465954062378) (lf 127008828350631) (lf 127008828350631)) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 125351036780555) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15235113123) (lf 128649974693928) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 999873890375729160) (lf 120410416455883) (lf 120410416455883)) (lf 135255098540210)) (node (node (lf 1187857) (lf 1035944471856726100) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 8634031089679745056822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 6125039689778361270292) (lf 14027432081) (lf 14027432081)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 837753101628162072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 1035940071327055948) (lf 12550856883) (lf 12550856883)) (node (lf 122610177917086) (lf 101165807730720) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (node (lf 8121000009) (lf 108863999754308) (lf 8121000009) (lf 8121000009)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 954846693215076376) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 1026906485001322524) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 6125057697579801018376) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 122060287754334) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 900819990092513334) (lf 1155085) (lf 1155085)) (node (lf 56628540153895) (lf 8412616112101741101100) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 7305577262904345001996) (lf 59928820162629) (lf 59928820162629)) (lf 25636487262)) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 8043699252721969889338) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497259730) (lf 118757188468756) (lf 14497259730) (lf 14497259730)) (lf 3326251)) (node (node (lf 119307280507029) (lf 8486529178191163850776) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669479) (lf 8634103163766457532500) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789603) (lf 104465954013220) (lf 15369789603) (lf 15369789603)) (lf 3440987))) (node (node (node (lf 872488965) (lf 954848891969896476) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 1035927976698888232) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 855777396815904776) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 999917878491463760) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552966797) (lf 102263910498362) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663461) (lf 981879282807259180) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 855771899526119436) (lf 5436465223) (lf 5436465223)) (lf 3227913)) (node (node (lf 12013756563) (lf 126453166309478) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8634112156672061128762) (lf 11879702699) (lf 11879702699)) (node (lf 119311240331416) (lf 891795194289618966) (lf 119311240331416) (lf 119311240331416)) (lf 3424567)) (node (node (lf 119309428007049) (lf 7822194192156302082076) (lf 119309428007049) (lf 119309428007049)) (node (lf 172627285393450) (lf 1026940569861783642) (lf 172627285393450) (lf 172627285393450)) (node (lf 15369781412) (lf 118759605190694) (lf 15369781412) (lf 15369781412)) (lf 3359083))) (node (node (node (lf 1105927) (lf 94567328481320) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 1026932871938015272) (lf 2617548835) (lf 2617548835)) (node (lf 972891882211819656) (lf 936849886690279432) (lf 972891882211819656) (lf 972891882211819656)) (lf 974931)) (node (node (lf 1433745) (lf 1026932871938015243) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8412616117599299239990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 891789696731480076) (lf 14966972615) (lf 14966972615)) (lf 3178773)) (node (node (lf 117108525670533) (lf 981868287690604568) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288702993) (lf 981894677983346760) (lf 3288702993) (lf 3288702993)) (node (lf 122060489244826) (lf 101165405077530) (lf 122060489244826) (lf 122060489244826)) (lf 3178821)) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 828743704423596040) (lf 105015844192430) (lf 105015844192430)) (node (lf 1108016365720846534) (lf 101166881472560) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375481))) (node (node (node (lf 110511187370117) (lf 128652189450280) (lf 110511187370117) (lf 110511187370117)) (node (lf 6778298403) (lf 119854821228584) (lf 6778298403) (lf 6778298403)) (node (lf 129207314784459) (lf 8191246156226359771144) (lf 129207314784459) (lf 129207314784459)) (lf 8121147479)) (node (node (lf 5435957261) (lf 116556286296075) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 1053942375477067830) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 855771900062990356) (lf 5839167571) (lf 5839167571)) (lf 3391773)) (node (node (lf 100615582834835) (lf 8486403077401597247512) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 8634058123372137234508) (lf 12550824083) (lf 12550824083)) (node (lf 122610177917086) (lf 118759605141536) (lf 122610177917086) (lf 122610177917086)) (lf 3490125)) (node (node (lf 18143888187405) (lf 8633995046589074866204) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 6125012661583527231496) (lf 14161633475) (lf 14161633475)) (node (lf 1621351947657871400) (lf 122058139484228) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 85770966892555) (lf 155653) (lf 155653)) (node (lf 88521223397525) (lf 954848890963263516) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 7453178234893030866952) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030211084331) (lf 936859785516154954) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 900803497552822404) (lf 918828887084204043) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6778298373) (lf 126451891093544) (lf 6778298373) (lf 6778298373)) (node (lf 8634004080183119200394) (lf 8781650052977196253192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986798679)) (node (node (lf 5436088337) (lf 126452897726550) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 981884782378696758) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 972865490374623252) (lf 14295916739) (lf 14295916739)) (lf 3227941)) (node (node (lf 819738705199775878) (lf 8412634115505134338072) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 20669825044) (lf 8634112166567665778764) (lf 20669825044) (lf 20669825044)) (node (lf 23622975520) (lf 999887084515262496) (lf 23622975520) (lf 23622975520)) (lf 3375445))) (node (node (node (lf 1204359) (lf 1035911486507892760) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 837764092583575592) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 7453223270889304653832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742821) (lf 999907975236206660) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 8043699245025388494892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 8781316788803793485836) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3227907)) (node (node (lf 3422724115) (lf 1035953265466703883) (lf 3422724115) (lf 3422724115)) (node (lf 792728653582860428) (lf 8486457139288823463994) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 972865490508840982) (lf 52232641470487) (lf 52232641470487)) (lf 3211569)) (node (node (lf 119307280507017) (lf 918820090991149084) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 1026940568519524438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 999889283538518052) (lf 15772442787) (lf 15772442787)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 1026906486007955484) (lf 2483134469) (lf 2483134469)) (node (lf 270361) (lf 1035930175722176552) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 828759097586614280) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791)) (node (node (lf 253969) (lf 1035937874518523976) (lf 253969) (lf 253969)) (node (lf 2751782921) (lf 8634058105779951190060) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1946361877) (lf 702645107438092312) (lf 1946361877) (lf 1946361877)) (node (lf 12819226795) (lf 918844283200045128) (lf 12819226795) (lf 12819226795)) (node (lf 50033349713947) (lf 6272613645666841002010) (lf 50033349713947) (lf 50033349713947)) (lf 3473723)) (node (node (lf 7969822190145161576584) (lf 774704905868115996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276699) (lf 1035953266674679908) (lf 105015911276699) (lf 105015911276699)) (node (lf 7449927719) (lf 999903582021730342) (lf 7449927719) (lf 7449927719)) (lf 3162479))) (node (node (node (lf 1122439) (lf 112155286634507) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 1026937269984591912) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 936853185225162760) (lf 58829979623499) (lf 58829979623499)) (lf 1666396739890462770)) (node (node (lf 1302663) (lf 116557292945492) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 918834385313693750) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448841) (lf 6125012668180596998164) (lf 5436448841) (lf 5436448841)) (lf 3211543)) (node (node (lf 954848892909928580) (lf 8412490000317058220056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 1053952272021405768) (lf 1466419) (lf 1466419)) (node (lf 6376087639) (lf 855774099891585056) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 120409073901723) (lf 7822320292945868685340) (lf 120409073901723) (lf 120409073901723)) (node (lf 2621488) (lf 8191020976244990836744) (lf 2621488) (lf 2621488)) (node (lf 9076870067985174806694) (lf 12752191556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 9060679691) (lf 286731) (lf 286731)) (node (lf 720662262378037388) (lf 85769960734748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150469) (lf 855771899257683976) (lf 55530505150469) (lf 55530505150469)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 1026915282369413164) (lf 221195) (lf 221195)) (node (lf 94569074278532) (lf 819749695953223724) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 6051198665889813790732) (lf 1679437) (lf 1679437)) (lf 16577773750)) (node (node (lf 11879456909) (lf 9060679766) (lf 11879456909) (lf 11879456909)) (node (lf 59926672416805) (lf 1053942376416755766) (lf 59926672416805) (lf 59926672416805)) (node (lf 981901281160872082) (lf 8191102047635353419796) (lf 981901281160872082) (lf 981901281160872082)) (lf 3309863)) (node (node (lf 18143619768341) (lf 8486457120597125791768) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 1026937269984608340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806339) (lf 8781650066171335786528) (lf 6778806339) (lf 6778806339)) (lf 3539285))) (node (node (node (lf 1335435) (lf 83572212826136) (lf 1335435) (lf 1335435)) (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 828753600028393480) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 122060286967876) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787525) (lf 1026922976333217803) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875298467) (lf 918828890037256236) (lf 127005875298467) (lf 127005875298467)) (node (lf 13960323274) (lf 855768600991186956) (lf 13960323274) (lf 13960323274)) (lf 3350935)) (node (node (lf 10134659219) (lf 125353386246244) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1026922976333447226) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 855775198732140566) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375413)) (node (node (lf 119307817394325) (lf 1035913683047612444) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653868811560468630) (lf 1035953265466703958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 828759099599880230) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 1035913685531148316) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 954873077803057192) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4899512329) (lf 7453277314084833198088) (lf 4899512329) (lf 4899512329)) (lf 1076488969238724782)) (node (node (lf 385055) (lf 109960223457352) (lf 385055) (lf 385055)) (node (lf 3288670217) (lf 8634112148975479734316) (lf 3288670217) (lf 3288670217)) (node (lf 14027448523) (lf 972874285930905612) (lf 14027448523) (lf 14027448523)) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 8043483061248158040088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 954873080219074632) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 7453205266386399789082) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425)) (node (node (lf 85231410240267290920763402) (lf 8043600157037493141532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 5534653800828964536328) (lf 104466155454618) (lf 104466155454618)) (node (lf 61029808136231) (lf 8781559997477323096102) (lf 61029808136231) (lf 61029808136231)) (lf 3482023))) (node (node (node (lf 1122313) (lf 119852807553035) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 119852807929896) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 909801896486141960) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859795)) (node (node (lf 1695903) (lf 1026937269984591883) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 8633995060882726027318) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448521) (lf 7453178241490100633620) (lf 14027448521) (lf 14027448521)) (lf 3326231)) (node (node (lf 47832447000599) (lf 8412535036313332006936) (lf 47832447000599) (lf 47832447000599)) (node (lf 417811) (lf 8634031101774372962380) (lf 417811) (lf 417811)) (node (lf 778271) (lf 828755800662294560) (lf 778271) (lf 778271)) (lf 3162443)) (node (node (lf 8043618172539944263818) (lf 8486403079600620503068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1597507) (lf 828744803935240200) (lf 1597507) (lf 1597507)) (node (lf 8121016393) (lf 14497071288) (lf 8121016393) (lf 8121016393)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 900803497418096664) (lf 548899) (lf 548899)) (node (lf 87971467526284) (lf 981870488727535644) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926681115941660810297348) (lf 7674566185375712411656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13355929156955920744490) (lf 14497071172) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1269899) (lf 94566053412875) (lf 1269899) (lf 1269899)) (node (lf 1026915284114751620) (lf 819749698234925100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 828743704692031500) (lf 59928551710789) (lf 59928551710789)) (lf 210014640652382)) (node (node (lf 14026940553) (lf 1026940571136852058) (lf 14026940553) (lf 14026940553)) (node (lf 11068532859376786292772) (lf 8633977048683239768122) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531270608053633044) (lf 118759605043220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195179)) (node (node (lf 88520954929301) (lf 1035911484024733720) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 8634058127770183745620) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 972870989006585892) (lf 15504023779) (lf 15504023779)) (lf 3490135))) (node (node (node (lf 1597603) (lf 900805696441352220) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 918834384642424872) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 7453232278088559411208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960551) (lf 999917877820375110) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293049477) (lf 1053944574500093963) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981061849222) (lf 8486457131592242069548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13960323212) (lf 6125039685380314759180) (lf 13960323212) (lf 13960323212)) (lf 3383707)) (node (node (lf 10403111059) (lf 1053968765970890854) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 981886981401952314) (lf 3154468903) (lf 3154468903)) (node (lf 14564360392) (lf 118759605059606) (lf 14564360392) (lf 14564360392)) (lf 3522869)) (node (node (lf 101715631349897) (lf 6862963500321660567580) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416630936) (lf 128650914381910) (lf 12416630936) (lf 12416630936)) (node (lf 13134568224772871192612) (lf 891813892429758502) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 85770967646236) (lf 11074117765) (lf 11074117765)) (node (lf 88521290481808) (lf 109959216431144) (lf 88521290481808) (lf 88521290481808)) (node (lf 119310502125705) (lf 101164197117960) (lf 119310502125705) (lf 119310502125705)) (lf 1712305)) (node (node (lf 1187979) (lf 112155958018059) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 837769594302578742) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 936849886958714892) (lf 13893198023) (lf 13893198023)) (lf 3260687)) (node (node (lf 86321931657349) (lf 702645112806801432) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719401) (lf 1053952271081717832) (lf 3288719401) (lf 3288719401)) (node (lf 122610245001371) (lf 828753601236353050) (lf 122610245001371) (lf 122610245001371)) (lf 3506497)) (node (node (lf 87421711769747) (lf 819740902141902876) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 7674476113383164837896) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941383) (lf 118759605223466) (lf 135805726941383) (lf 135805726941383)) (lf 3506547))) (node (node (node (lf 79791760605869319544422404) (lf 125353654517800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8338730055520019054755) (lf 8053768232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 7453376393276635529224) (lf 129206509478091) (lf 129206509478091)) (lf 2023543)) (node (node (lf 1140957193) (lf 1053958870097805396) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 954863184614424630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399313) (lf 6272613642368306118676) (lf 14027399313) (lf 14027399313)) (lf 3277083)) (node (node (lf 84023517546404981246148614) (lf 7822320290746845429784) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 1053954470104973388) (lf 12282388643) (lf 12282388643)) (node (lf 14967062686) (lf 891813892027105312) (lf 14967062686) (lf 14967062686)) (lf 3375437)) (node (node (lf 18143888236565) (lf 918820091662532636) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7453160220494521352200) (lf 13624729795) (lf 13624729795)) (node (lf 8120999977) (lf 111063023042628) (lf 8120999977) (lf 8120999977)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 83571944112152) (lf 1204357) (lf 1204357)) (node (lf 6375612447) (lf 8634112140179386712092) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 6493992579054663139336) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 130856380776558) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42333143932933) (lf 100061329932299) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540137507) (lf 8486403088396713525292) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 7453151215494289850380) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 119854821228551) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 8486421110491804434490) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551708308) (lf 8191246162823429537812) (lf 118761551708308) (lf 118761551708308)) (lf 3391789)) (node (node (lf 88520954929289) (lf 1026904285978066968) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 1026937271326900308) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772475619) (lf 936849888569327652) (lf 15772475619) (lf 15772475619)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 954848888546885643) (lf 1409359877) (lf 1409359877)) (node (lf 270367) (lf 1053942375476805672) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 7305676339897124077576) (lf 44535120453701) (lf 44535120453701)) (lf 7449927727)) (node (node (lf 6346382602072256233604) (lf 918844284206678088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 1026915279752052780) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (lf 3260681)) (node (node (lf 14161240211) (lf 128650914381831) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1035930176930496570) (lf 11879702695) (lf 11879702695)) (node (lf 14564262040) (lf 118757322686486) (lf 14564262040) (lf 14564262040)) (lf 3522871)) (node (node (lf 6789122479188201341064) (lf 774704903586414620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 172627285393434) (lf 8634112174264247173210) (lf 172627285393434) (lf 172627285393434)) (node (lf 15369781412) (lf 999900283486847014) (lf 15369781412) (lf 15369781412)) (lf 3391851))) (node (node (node (lf 73735) (lf 102258474024971) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 1035940071326973992) (lf 2885984291) (lf 2885984291)) (node (lf 114362699792520) (lf 118759604944904) (lf 114362699792520) (lf 114362699792520)) (lf 974899)) (node (node (lf 1695889) (lf 1035940071326973963) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8486403093894271664182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 118756651597836) (lf 16040714439) (lf 16040714439)) (lf 3195157)) (node (node (lf 702645114753925252) (lf 1026904284635398168) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215841098488869093392) (lf 8486529204579442917448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060489179290) (lf 936849887898239002) (lf 122060489179290) (lf 122060489179290)) (lf 3195205)) (node (node (lf 120407060603027) (lf 8412553052910864777244) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 666607516205088776) (lf 105015844192414) (lf 105015844192414)) (node (lf 1108016365720846502) (lf 118759605272624) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 9060679720) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020234789) (lf 1035953265466703912) (lf 3020234789) (lf 3020234789)) (node (lf 120410416439491) (lf 8191264170624869285896) (lf 120410416439491) (lf 120410416439491)) (lf 8121147447)) (node (node (lf 2214731785) (lf 116557561659476) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 100063611895862) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 720657308803399700) (lf 6107603027) (lf 6107603027)) (lf 3440925)) (node (node (lf 100615985504407) (lf 8633977029991542095896) (lf 100615985504407) (lf 100615985504407)) (node (lf 837769598262853778) (lf 981896877006602316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6376005665) (lf 999900283084193824) (lf 6376005665) (lf 6376005665)) (lf 3178833)) (node (node (lf 1279039888305635348) (lf 918820093944234012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 6272586614173472079880) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843396739112) (lf 130854232637508) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 116557292929035) (lf 286725) (lf 286725)) (node (lf 88521223397517) (lf 1026906483659030556) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 7674539163777948139528) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930565173323) (lf 118760813297738) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 900803498022609030) (lf 954857684640038923) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88255274378863047984037892) (lf 128650914381864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478226456714) (lf 5534689831825006821388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986798647)) (node (node (lf 5436219409) (lf 126450683002891) (lf 5436219409) (lf 5436219409)) (node (lf 59926403964965) (lf 8634103147273783115830) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 8191075026037589147668) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 819742003801809030) (lf 8486421091800106762264) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 1035940072535146572) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 972886381901168672) (lf 1859683) (lf 1859683)) (lf 3391829))) (node (node (node (lf 1335431) (lf 1053925885017407512) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 900814488306286632) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 7674584199774221926408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 1071965570347876420) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017453136398098442) (lf 954865381221548043) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 8412634126500250615852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124496039062568972) (lf 6125012663782550487052) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3252619)) (node (node (lf 5570207763) (lf 1035953267949748324) (lf 5570207763) (lf 5570207763)) (node (lf 96768634470540) (lf 8634031091878768312378) (lf 96768634470540) (lf 96768634470540)) (node (lf 47834326425623) (lf 8191075027137100775446) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 119309428007063) (lf 954848888546983964) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 1035947767908483158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 8191291207615796346916) (lf 1876069) (lf 1876069)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 1026906483658555403) (lf 4630618117) (lf 4630618117)) (node (lf 270353) (lf 1053944574500093992) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 855780695350837256) (lf 4899528713) (lf 4899528713)) (lf 16040911055)) (node (node (lf 385041) (lf 1035937874786959432) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 981879284820557868) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 855775198061051916) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 5704458261) (lf 6346382606463792283672) (lf 5704458261) (lf 5704458261)) (node (lf 16040452267) (lf 954873077937373256) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 828750302701420570) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491)) (node (node (lf 7969822190145161560200) (lf 7379517370382741323804) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 1053967665184194660) (lf 105015911211163) (lf 105015911211163)) (node (lf 6912794663) (lf 891803990382641190) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 1237127) (lf 112159514787880) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 1035944469373550632) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 118760007598088) (lf 58829979639883) (lf 58829979639883)) (lf 2023651)) (node (node (lf 1433735) (lf 981901273039798283) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 8043699250522946633782) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396576851988690042896) (lf 6272586620770541846548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227927)) (node (node (lf 954848893111279748) (lf 774702706844860440) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 450611) (lf 954875276960628812) (lf 450611) (lf 450611)) (node (lf 778331) (lf 972867690203217952) (lf 778331) (lf 778331)) (lf 3260743)) (node (node (lf 120409073868947) (lf 900805693153017884) (lf 120409073868947) (lf 120409073868947)) (node (lf 2621472) (lf 5682272789415183171592) (lf 2621472) (lf 2621472)) (node (lf 8121016421) (lf 108864403341382) (lf 8121016421) (lf 8121016421)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 702645113813434392) (lf 548875) (lf 548875)) (node (lf 87971467575444) (lf 8412697168098940895260) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042021381) (lf 720650711733633032) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355938164705535475786) (lf 122060287705182) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 352267) (lf 1035922479140667403) (lf 352267) (lf 352267)) (node (lf 125355869642914) (lf 8043600165833586163756) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 6124985642184786214924) (lf 44535388921925) (lf 44535388921925)) (lf 25233924214)) (node (node (lf 14026940557) (lf 8053768203) (lf 14026940557) (lf 14026940557)) (node (lf 59926672416781) (lf 900822185827434554) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 104465953882132) (lf 1744981) (lf 1744981)) (lf 3326247)) (node (node (lf 13745439023113) (lf 954846691940007960) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 1053958868151484500) (lf 105015777091763) (lf 105015777091763)) (node (lf 6778806307) (lf 6494001601647080685604) (lf 6778806307) (lf 6778806307)) (lf 3359063))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 1597579) (lf 1597579)) (node (lf 12819095707) (lf 1053936877918584872) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 855775197792616456) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 8781560015069509140550) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 1026922978950807610) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 954857684774584364) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 7305604284502109274124) (lf 114362968260748) (lf 114362968260748)) (lf 3449251)) (node (node (lf 10403094675) (lf 125352379449355) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 1053944574500323386) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672278) (lf 8191102048734865047574) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391797)) (node (node (lf 101715094446217) (lf 1053928081825529884) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 1053967664244621398) (lf 12416630936) (lf 12416630936)) (node (lf 7315693605) (lf 8191147093527231856678) (lf 7315693605) (lf 7315693605)) (lf 3539297))) (node (node (node (lf 10000343173) (lf 1053928083772227612) (lf 10000343173) (lf 10000343173)) (node (lf 725166411895472272) (lf 109956934729768) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436416009) (lf 7674638242969750470664) (lf 5436416009) (lf 5436416009)) (lf 1958097)) (node (node (lf 647199) (lf 109960491892808) (lf 647199) (lf 647199)) (node (lf 10920688686960707141640) (lf 1035922480349102124) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027448519) (lf 104465953816588) (lf 14027448519) (lf 14027448519)) (lf 3162383)) (node (node (lf 86321931657363) (lf 8412417942723020161048) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 981894675970048072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765570287405265141786) (lf 972865490777276442) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 8412535038512355262492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 855760904141242376) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407143526599) (lf 8781650069469870669862) (lf 131407143526599) (lf 131407143526599)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 119856096297000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235080355) (lf 125351037157416) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 936823494653018120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859763)) (node (node (lf 1695919) (lf 1026937272601968724) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 918834387595395126) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432137) (lf 972862191839690772) (lf 14027432137) (lf 14027432137)) (lf 3162395)) (node (node (lf 47832447049751) (lf 819738703118647320) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 954875279242330188) (lf 3959873587) (lf 3959873587)) (node (lf 6376087639) (lf 828759099197227040) (lf 6376087639) (lf 6376087639)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 8633977032190565351452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294659) (lf 855766401699463176) (lf 4765294659) (lf 4765294659)) (node (lf 8121016361) (lf 122058542874718) (lf 8121016361) (lf 8121016361)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817896196046872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 972865489569316872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13355938164155175485482) (lf 999907981678854214) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 94567329103916) (lf 1400971) (lf 1400971)) (node (lf 125355869642884) (lf 8486340038001930223660) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 855765302456254476) (lf 42336231399437) (lf 42336231399437)) (lf 25636552814)) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 11068532857727317475340) (lf 900822188109135930) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 186922681532436) (lf 999900282278887444) (lf 186922681532436) (lf 186922681532436)) (lf 3244331)) (node (node (lf 84122774184073) (lf 83570937479192) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 981901275053113428) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772459235) (lf 828759099465662500) (lf 15772459235) (lf 15772459235)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 918820090991050763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966841503) (lf 981884780365135912) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 7674593206973476683784) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833839) (lf 8781650087062056714310) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 102263642062906) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981531652230) (lf 8634031084182186917932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 6272613637970259607564) (lf 1695823) (lf 1695823)) (lf 3178761)) (node (node (lf 12013723795) (lf 126452897874022) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 8634103149472806371386) (lf 7449468971) (lf 7449468971)) (node (lf 119311240331416) (lf 999900282413105174) (lf 119311240331416) (lf 119311240331416)) (lf 3359031)) (node (node (lf 119307817394313) (lf 7379472334386467536924) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515672) (lf 8486529214475047567450) (lf 1515672) (lf 1515672)) (node (lf 1876194) (lf 909828290939273254) (lf 1876194) (lf 1876194)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 85769960259595) (lf 11074183301) (lf 11074183301)) (node (lf 88521156264080) (lf 954875276826345512) (lf 88521156264080) (lf 88521156264080)) (node (lf 119311039013001) (lf 891813890416492552) (lf 119311039013001) (lf 119311039013001)) (lf 15973613744)) (node (node (lf 1187975) (lf 981896874993221643) (lf 1187975) (lf 1187975)) (node (lf 58827831894059) (lf 900819986804178998) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 118759604977676) (lf 14966972619) (lf 14966972619)) (lf 3293455)) (node (node (lf 117108525703317) (lf 900803493189976088) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703017) (lf 109959216545864) (lf 3288703017) (lf 3288703017)) (node (lf 120410684874907) (lf 855775199000576026) (lf 120410684874907) (lf 120410684874907)) (lf 3522881)) (node (node (lf 102815008792731) (lf 7379535384781250838556) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 8190984947447971807240) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143297191) (lf 972888581595545642) (lf 131407143297191) (lf 131407143297191)) (lf 3539315))) (node (node (node (lf 79791760605869320014209030) (lf 126452897726504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351717) (lf 1035947767908483112) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 7674737322161552801800) (lf 120410282221763) (lf 120410282221763)) (lf 991351)) (node (node (lf 2214731789) (lf 1053958868151468043) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 981884780365398070) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 941365585509941392) (lf 6493974571253223391252) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326235)) (node (node (lf 84023517546408279848181766) (lf 900803494129762328) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 112158239801420) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 909828290536620064) (lf 122610177917086) (lf 122610177917086)) (lf 3391821)) (node (node (lf 18143888236557) (lf 8412634117704157593628) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 972859992011096072) (lf 14161600707) (lf 14161600707)) (node (lf 6778593321) (lf 114361557975108) (lf 6778593321) (lf 6778593321)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 981868290979348504) (lf 1335429) (lf 1335429)) (node (lf 2080595991) (lf 1035913684256079900) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 828752500516749320) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 909835981346619460) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 42334217805837) (lf 1026920777309929483) (lf 42334217805837) (lf 42334217805837)) (node (lf 88858040197222780681601030) (lf 8633977040986658373676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162573) (lf 7674512144379207122956) (lf 59928820162573) (lf 59928820162573)) (lf 3187075)) (node (node (lf 1204243) (lf 119855828107354) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 8633995063081749282874) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708308) (lf 972891878654083092) (lf 118761551708308) (lf 118761551708308)) (lf 3457325)) (node (node (lf 101715631349911) (lf 1035911485232824344) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 8634112170965712289876) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 118759605174308) (lf 15504007363) (lf 15504007363)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 954848892238331932) (lf 2483101701) (lf 2483101701)) (node (lf 2214830105) (lf 100063611633704) (lf 2214830105) (lf 2214830105)) (node (lf 4899528773) (lf 7453250292487068925960) (lf 4899528773) (lf 4899528773)) (lf 13503516619794991923246)) (node (node (lf 7526974222789667537028) (lf 954873081225707592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2751782949) (lf 94566053756972) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 7453205258689818394636) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 128651921129578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 1053944575440011322) (lf 12819243183) (lf 12819243183)) (node (lf 119311240331416) (lf 8191246163922941165590) (lf 119311240331416) (lf 119311240331416)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 8412490002516081475612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 172627285327898) (lf 1035947769116541018) (lf 172627285327898) (lf 172627285327898)) (node (lf 1876132) (lf 1071957877524906022) (lf 1876132) (lf 1876132)) (lf 3441003))) (node (node (node (lf 188423) (lf 102263909990440) (lf 188423) (lf 188423)) (node (lf 3422855203) (lf 1053954470104891432) (lf 3422855203) (lf 3422855203)) (node (lf 118760746303624) (lf 999900281473581064) (lf 118760746303624) (lf 118760746303624)) (lf 811091)) (node (node (lf 1302667) (lf 1035940073810214988) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 8633977046484216512566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 999917873928060940) (lf 16040845519) (lf 16040845519)) (lf 3227925)) (node (node (lf 7822122132367603810436) (lf 1035911484024356888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 8634103157169387765832) (lf 11879702701) (lf 11879702701)) (node (lf 120410617757850) (lf 118759605092378) (lf 120410617757850) (lf 120410617757850)) (lf 3227973)) (node (node (lf 120409073885339) (lf 8486340029205837201436) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 7305577260705321746440) (lf 105015844126878) (lf 105015844126878)) (node (lf 1071983720075411622) (lf 118760007925808) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633))) (node (node (node (lf 684626317392527492) (lf 8053391371) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357437477) (lf 1053967664244621352) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 972891877848776712) (lf 129207314800843) (lf 129207314800843)) (lf 974951)) (node (node (lf 3288473609) (lf 119855827861590) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8412697182392592056374) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7305631310497920057364) (lf 6107619411) (lf 6107619411)) (lf 3473693)) (node (node (lf 100615985488019) (lf 900803496411463704) (lf 100615985488019) (lf 100615985488019)) (node (lf 20669939748) (lf 8486529206778466173004) (lf 20669939748) (lf 20669939748)) (node (lf 23623090256) (lf 891817190561988640) (lf 23623090256) (lf 23623090256)) (lf 3211601)) (node (node (lf 1279039888305635340) (lf 8412670146501176623132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1017928978064261315) (lf 855768600722751496) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1621361843262521384) (lf 118760544862278) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p34023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121a7d0c10d01e13e7e02e80d30d9e1f9c35b8073000e3e1a7cec36101e13ca60698f2902e53e6e0868f98891702642454f9980d20cf407842918b4e0a427cbc03b01491c5e35d87169f1703fc2608f8a9f2712e402e83f31f253e5602e8f93888a108a7c8c0ff098e171c7c546d381a61b4c35d80728db31b640694f8f80ba06440b94f8d8d761e027c5c2cd088e1a9e02e86a69f131b3c0694f87852e0a823e8c7ef0fa219927c2c05d057a00fc0374f318d761c9a787c19101fa0b0419880108e1b0174020844d00e1004602e8f310f461c3414f8011000e3c3a798c05d0d7e1bac7984f279e4e0a927c1c6e70de53c4600b80d31e221a827c0c12d1efd061603381849eff019c11a81828ebf1f643af4f7d84ca0c9a3b5c74b0ed53c8e79180d29ef7015418f826505191b4636880d29ef33d8c1f54f77821a0d8a7bac2631e313dce0d583b69ee3017407a80a100e23dbe35d86c69edb13fc2b285489df701a477d4f6b867e0f7a16dc08f05b53da61ab83ea9ecf1ff43a0c7ef0e811c663c1874b0d991b2e38c87a30d953d96086832106c53cfe049810d06423cfa7b1c7df0ea13d8619e82b09ebf1a443ee87ef0fd91c463e687109e5f03640728f2e9ebb019c09681848d631ac43c54efb867a3bea754cea90b013b5e3fe87998fde1e6239fced70e7d1f7e3f087de8daf1b5c0694f5b8f2a1eb440047878fde1e1a7acc36907013d5e1f28edf9dbe1cfa7aac6810ad21a627a9c36906fd3d4611783e29e9f0dbc1de4f2182163c823fcc7fb0ff23bb27a6c4d301e13d2e26f85768e0f04243834eff81b2037c77f4f4786d23d1a389c7e70e251c263ec87088d771f6435d4f4980be034c79481789e8f0dfc76483bc9e8b1fec39f47258232095238ac7150e4a0d72748c04f1d211b163f486c49e073c0c1ae4e618cca1a4473087ce9e871ad434c4f418d6a3bb279fc05501793cf63f487149e4f3c9c3844f3580c23cd2791c6cf0fce1b0a383c093009a02f2356c04d009e084a355c76b01a61ab436c469f8e0e1c3434f86ab0d6e1da479147658da6034a353c0d30d9e1b4c34f86a70d6e1d94791cf2300e53cee06984230da63ce63ec87649e6f1c343d187689e6b09841504f3387e614a42144f3180de00140b847258fd21c92797c04f00fd3cb604c8f2b899a03c2792cf2501a51b9e3ec86e69e531b9c793c7d90da53c9636a8e8d02e11ca635587289e4700242114f218126082c77f46e38fce1b8a351c05f0d453c7e0c5807e9e3b017c01f80fd03223c6e0378f0181a63c0435b4f19869201a41c982b08deb1f1c37a4f0b9e161c1a78bc21f02e13c563f387069e27019403f46f18fd21bc23b0c7e70ec13c463f486d083db02540f6470b81b20d8a351c12901a61b4436986a30d4e1bc437381cf0aca05ca374c6e90f8e1c2a787c17100de3c363718f0b8fce1ada36ec7e90db93a0e04c8e829e131aac3864f078ffa1ef63f787bc852f1c3406986ab0dad0a3e147801f052d3c16130829e9e07034c3918f018fce1b3a77fc05301793bf603483491df7098c158408580ca021277cc021006a0a3277bc67f1deb1a5c35ac7f90d6a1fae3f5869087bb138c25641f1812a07c21edc3dd01d60f6a39ec0ed07bd1ace359873c9d933b2439f426f84da09bc33946b18d621f8a779c23f0b013bc605884b49ddf072c0fe4eed8cee1a6275fcebf0e7d1cbe3f7872e8d5f1f7c357875107c93bae1a883e48efb1a7c3be84e69dd31a1420f852c9dcf08dc1ef8ee581de15e2768c6910b063b443f64ee38eaa0f9a770c269006d3b7e35a874c9dbb1a0c34c4edb8e9a3b6612283e69daf1ad43a683e69dab1d3439bc7fb0e6d3b4e2bf87871da31fbc3d34ecf84860f9a766c157041d1cc639883e70d5e1d42765c7f91d931fec3964ec787023a1e3488e870e611f4e3e986649d8b1bf43c4c7e10f111e5e3cb87fb0df13b0e3cf87ad0e8d1e163c28ec18ff61e5a75fc7fb0fb53af608b83629d771abc39d838a9d7319943cd87e10fa51e3e3fd878e9d6f0f341e7837905e93ad637e8eb38fc21cc2758c34505e53abe1a182f49d5b11ec2564eab8afe3aa63ef87e10f513a9e34183889d4b13ec2884ea384ce09941e84ea1879a0f4404b8265068a0bd274fc065022601fa737c3f51cdd3a7604c84d507ea122a74dcc7f088631e274cc15d00620a4a000c00700020cc41508e9786ba1c1c3f387229d2b036406e85729d270374076824e886301ac2184e9180ca04440d480809d1f1d9c746c7c70dd13a2e07180e9006d3a2634887b31d0f1f843f8426984ce09a43394e8580d613542184e8389ae122a740c065023206dc22b80809cff137c0784e7d8266143273dc22b0ae539e62b385829cef044403281b500fd39d60d6853e84af035c072825284a3095c06c82509ce703ac1294e7180ca044c0414e6f813213542414575845609322b8c57501da15c2736c4d10aed39ae2678453086139a634883e50fda1fbc3a74e6788ca189c732c5471cc71a443cb8e618ff61faa72fc26b05e51ec63f787b09cbb0c5472dc6910e3e1f343f94e598ce219a4116822f074d395e2eb8e409cab1a5c729c7db1ca31fec3fc4e4f8cf61a3a726c13d03d5392e33e868e9c93141428380369c8f1a3c722c65d06fd390e1b783ba9c8309ac1a182b89c7f159471ec4ff0a8d) (ReplayFast.packedGroup 6 0x1a3a836c58b0c2941ae27e854c9ea30d141e38f50a0d301843b48f391e121d9400682a0a0cf024426287aca0cb024c08580f0a0c7007414650618d8a1d8a82fc3f3088e4176211905b8efa01ca82cc4db044a154c2b950578456046479147ef80be14a43f78e8f02f11f86021805f01ee41543f086e30d8541560fd80a0a0a7010407f82cd089a01ca828c59d0c39413e0208441084641363be8070a097013405f4d01826a3402824c22d026a07a2726c5531c99411e2e1863ea08b0cfc1b150438ce609a401b8599052941060978225040a07a281fc0fb008e1274052503d83d207b409e8558a077082c128503988ae021a7e1c5a51f8540de2a08572a06b13442bc5033806604c409984390b9f173c2ea867287f30fe41fb867285bf3cf416f4f0b9e160a82818c4cf086540be19f8ebca05b3a8c1494f8584b63e14785829ea05711540405029897a1eb2813c067046603c2812c03b0896127403890239ede028a810c2350301407e24e84e6a03b0074789501b8b2e16da7f4c04f1fd1406680983dea02f0d041b14fb580ce3ed280ac3370ec9404e1f0901186e60f42807c33f046e3ea273fc2371cfd40361f78420a017190c0784fc98466019c7e4500989b610e2803c3310b8a18fa73fc34d1cfd40162cb8622a0071b7c3634fb9807603d47dc500186d20eea7ffc49d01453ff61c383d89ff700d41494ff9899e10c27fbc37f1feb1cbc3a783e49fe7133c27b4ff18f5a1b6435b876b00e600242104fef8662171474bce9705413fb629481788ccb1d243324feb82063e1a7f4c1af1e253f9e0b98f83039d1b2e36580a09fcb1aec0394fe380a23c4a7f0c5c71fbf0fbc2114fdd899e10e27edc34d1fb313740784fd788a61b527eac34d07bd3f4e74485b49f0f0cbc7c34fd18f2a1f0a7e7c233030d3c5e3718f169f9b0ee41ec4fb981421b2c16e47178e2e01ca7d6c6911f2f1d5c1f34f9580de3c3478b4f91897e139a7c7c34d07c13e2e39b872c9f130cbc17f825d1f0f1c5416e4f71809e3c4a79bc7ed0f5615fa799c11909ed3c9e3bd87ec9e3b04b40c14f0f83223c5a1d5c43b0a790e8e1d1866b07553a6679b84228d47088435141978116065a3fdc0611f0d1fde0308f268feb02447c547f386623e4234fc0630d3d1fc610d8f1c8fdf130c79947e981163dc23f3c0571d311f8610d8fb88fb301ac7d647d784363e3a3e9c21b1e1d1f3625d8f948f97022c7cb407380ba01ca037c05d00dd01d602e807480e30174038407780ba01da0e6c08d03990a7e030829e814b022c05240a9811602a216ec08f05b9073e04681ce83a702340e9442580c61092211c0630845028604580a088d70244235442180c61082214c0630851109e03184268547018415142a780c20a9a150c06105410a9603082a482f3017c0bc417380be05ca0bac05f02e905de02f817682e3017c0b84469812211a2236c09108d9028e04580a2814f022c05342df811e0b7a237c09108dd074604681d080ff019c03f47c58fc21f4a3c9c7e10f251cee3f0873a8f671f843d947c18fde1f5a3bbc7ef0eed1c763f7871c8df71fbc37d46a58fb21a92382c7d90e091b7e3ec86de8f5b1f9c7c4469d8fce1a723b6c7e70f891d663f3876c8eaf1d643ab47498eb21d2239ac7590e691c863ac87208e071d6438147ab8f5a1eaa3cfc7ad0f3d1e563d687948f171eb43c5477b8f5a1dea380c7ad0e011eee3e687c08ef31f343bc47b58f9a1ed2354c7fb0d511d2e3fd87ba8c631d2c31847c98e961f2a3dcc74b0f711e0e3a587828f471e8c3e447b78f461eda350c7e90d411d763f4875c8d231fdc34847ed8fea1a423ebc7ed0d211f563f986908f9f1fc434846658fae19923e1c7d50cc91aa63e786648c631f0c31840178d52005a352c6a5002d1a8635080168d3b1a7400b4f0580c23c1278bc12900be3c5a7e2c2191f893f2e084804d1e253d860348f609d5f025c7574eb1812e3ac2735c06b1cd5120e04c84828183024c0604e5780d2395a158c0690561121604c84848913026424442b980d20ae215ac06905690ace03482b2856f01a415b42fb812e0bea179c09705e50bd604b82f485ef025c17b4e5f812e397a17cc09705f110ce03584328303019c0c0418980ce0622040c0650101021e0328086817f024c05f40bd812602f2061c0930185060e0338182810701940414e4d812a39320f5c09503d507a604a81e883df02540f7443580d610d221bc06b086d3a161fa8e849ce301447384e4180d239027e4c34d1e993f1e2cc83fe9f8b023409181f503993f0e2d180369f831ccc38fc7cd0e3d061e03381869a03019c113819d030132fe65f81f703ea327265fccbf03f234027dfc2bb06b93c7e026810900ca3c7a21cc06b08713ef611585789d273a4c2bc4abb8ad22aea3b9c74b0ee53a7e0288e9e80ff013c03f4fbb89de12b2377c7e70ddd3ee6090818d02e13ede04a82311f513ed611380f09f6705ec09f4f3b88863cea7d8c3470c991b560328051010515162a28e6081a71b540694faf80a239da7d6c11b099e03c27d5c4ff1ccd3ea608d8f2389a203c20cbcf23014901fe0cb807e8f8f03c401581828dc31f1c370477d8ec21ada367c0d30efa1b3a5d4c56917513c9e79380d29e0b0cd47824fa782363e8a7d2c7630edf1fa43b74fa3812e0cec07844878132)) (q (ReplayFast.packedGroup 6 0xd66048860d04c20d641509167a2ce1c3a1acc3590e370b7438d91678f9218fa1acc35922ce18fa8d0c7d50f76183a4c5c98b129e051c4ff498b828a05244c54819901e052440c4fdd828a051c41d47c780ce1f1a22fc45f1fba11828cfc04f0109456e32d865d22b546761149106a33711ec25951998b2a16da8cbc59705c6187a254c7d50ef212a28cac4750961464e2b38546a32302ec193518f8c5a09fc1ab8318a31b30b46d984411b69462e6d48db70c1a36fa8c4c7cf230f3acc1bf4f0b9e1601ca8c2c5891cc1460e04c80950ab946061f98f10a2ff00b4158517da21216023e1c7c30f1614428bdc4651c7d45e63198696a2ef1cbc7ac5175870245ce39a87e50d1d45c6049801b012e00b48b7c293065145b60498097064d45ae1b38380a2d3050410951678f461b5a493c92710ea179c43c49278bde17d44934925924a1a428b2ce871ea533d63ee8cb78e5e3d4a654c097195232dc0fb81f919e932de6548093012e32440fa8cb6a2c71194307516188ca151a8afc4fd0a25206e04c80951a85204640881450292206a408c811028e20fa8aec4650c29456e289838122b31cd43c64d45812602541084d438a06157a673c0df00560622653c093012a350c67281fb194d1d163dd87449953024c04b8095195235140fd8ce6a2af1eec308505f8982417a847c01b005a0a4a65dd08f0c2132b60498095197632b28a8c4fd0ace399a75dc67d22ad32ee8a88cfb03f232ea6a4cebb0ffd32b66568d48a2af0e2c34786b30fc945562b385489edf00ec0388f6f0f95454e3e287fe99d322c42884cad99d207ec656515183ea07dc64b4cc183f233028a7c34304d60aca8a6c44d059616c4528514b8e1a45267868170a28f0cf489d4a6594ca295c2038a4c86231cbc3e0831107093bde31486351ded451631482d50fd63d141dd514384e209cc33951419c7e159489fc799227b1e9c2c0513b84c60aca89cc5cd084d44de0948f28a26b024426187aca267043418e80c0a26308bc1e381e8a25f19fc34b512d822e44ae11480f0a253045c893c22b01e1449619d912485230bf4148512586360994179512387ce391e3a787510e5e1f7c72351218ff21f6a88fc58b0b69447688380f1012a0f4288dc493091e3262826d04d0841446676b8548a22f04640858c9ea0b712ec222905b084d44563068f88a227015c0b151118dea1b24051510f843e04a40e64f8d9f1a139a886c7570f41442e7b780a0a2131eac3f65107812e0d1407851058c3e3a72881c349056144060908129191143fe09d81f0a1fb1d3c1f34f2980be3ca27c1c21f039a3e0c0b950fb84ba0c1416d50f9822206dc04050f78b3e43d63458672a1e702cc19350f1865e097417f82dca1df13242e18422a1db08b409a81889267135449950eb878e3ac2874c10d0181439e7598750a1cb392c7298698a1c702ec10a50e1891e15fa86fce510d29436611d8580a1a713ec28950b189f642c285dc58121671eac40050b19eaa144c3c487fe82cf04bc0f4416182ce00740b050af8df61e9a83fc34507c124e6281851a8eef1ddc49c493387ea10ca492c70304011dd63ba84a6922f043c06048dd86ce1cd41bf48b18f161fb2447c5670b01212e281851c8eef1ddc3ee90aa9047189483f47778f821ddc492862d111e18ac46e8799104624cc48b87410df602340479077109643744584933811a024485e48f18cbe14422a7c56f0a9d22c61df88b08eef42ac3ee87bd0f321ddc41190bb11e224cc85988dd2162189c85750b18122022c25285b70b0e42c2859d0ab0fba1f04859888f0c5242ba859c09121561f743cc808d104642ec478906b122e1f8c3d587870e821bec04790d3109602ec86e9099216622c2869c08d01164242499c09121561f743cc808d104642ec478906b122e1f6c72887bd0f0e1d0437d808f0a2213e432f866321b2237486989330c2a18a41e0888f1162437483b884aa1bb02ec0ef8212a1a719dc2cb847b0ab2434c30e50db8c661a5286cc82321561f743bb8799217623c43c385110cc61cbc048808b094e189c49985970b7209dc1bf50bba176148286bc5030a41435631486138fd61d2c30950d38c66158c34a50d186ce0e2a867c7d50f761852866c66d0b6d432e0ef90c988f6157a863c7431d663d62862c2e907a142e685c8512a187165c30e50c188f6156285fc7010fd91dd63a58774a15b1e9c2bf490783be156a411d0ad120e23c433b868f0fba1f8c37d87ab0b0242fc4258157048a208a85fc141011a022c10050bd8ace152a85dc08d012213e4281854d122d241e0a090bb0a2613ec48350bb8cee42e63c587e30d1d42de27e879b216b1e2428950b38cc60f02858c091011e126c2058615124a42be80d8932a15b15a448350ab8cee1a3a854c34507bd429e209875d0efd42963ee868ea1471e9c3d487870fbe144c32d868ea143077401b509f82b6148284ec59b0b3200da84dc4e30afd42662898141042a12d411d84e30b09425e28185589f3b0d7c7ce50959ec60f9a849c1570a3942460a48200a11f1eec3ea508d8782422e7a286f8a1130ba430f50878fd60da47a283c0a10b0ba41e5508386d20f02840c26505e941fe048808f20d941f63ef87bea0f73d7c3475079a0de1bf283bc08d011607fe12181fea0eb3db4839d06f0f3541c63a1906f8fbe) (ReplayFast.packedGroup 6 0xeac09085e3087603a406b806900ca016c5ee86dd17aa2f4c5f0821b09ee1234255843f186231245e88331020607ec60a86c51b8d2f86032843f181d2f4e2f191f91b021b745ea8bdd197a06e40c583ab17a62f842608065181a0194623806900ca30bc09080e901ca0cc461b85290af2373a5f0c06518c52f4e2f191f91b021b745ea8bdd197a06e40c583ab0242039c034806500b6009c5f08c13186a31b4626821b07de012c08183311b8e1bc436286a11896096c61f8c2517a643ac1798c05077207d48874bd385fa0c7c82a8bd2986f086c0818f28984f0a342de4be18bc632f48fc8d810dba2f545ee81b917c1301e25984f697c3130407380e500d2019421f8c31181e31242e3821b02060b0c198841d0fed2f565ea809100ca31e4255843f18d92f560458065087e2f4236ec5e31b0201945ee8c4f23f232f40dc8be103160eac62d8c370662040c07380e500ca319436e91ad07bd1b760328c6f00960fbc10d8c370242016c6e386c50dba312c3508c4104b6301c613814d080a30447bd8bd49b8f1b946e386d098b736048fc8cbd0372316c5f04e1f870e3d42603c065004a07cc0fa9131180d371e20d817297bb360432a8bdc986f01a40328c371861360622385e29a971e1c2884cb383f607d46594d3b8476161268cc7ab0ea9336e3348671075932f62f1806523de481a63cc43b01d2035c27b4c77844631ae29481728bc701ac2f1900318d6178c03591f11c4531ae2f18c6b00d611346c04c6b98b631ac2f1806b089a3882635cc6b0436178c033806b089a34ea635c5e3075610ec07480d709ee31dc635848d032603f401e806b089a0b1403786b90d8a304466d4c6b81d2035c21d84f70956064c07e803d00d6016c3278c6b067211341628e1f20ce01ba63bc5e300d601a42268dc698d711347134c5b8afa352a608c1fb1821312e04782610d4130560218c1181ee028a482c6df0de521c602180f71979178e2f1890510e12f7e2db89378cda1482438c87d0be617b4438919910ed2416035806500d230cc2fc85f1058624dc62586530bbd178e032806b18ee315c2f18c79037230442be91f68bc70194035843b0a7a31e21d5c43b00d601942f191f91a320eac60a890523da2f7a482c06b00d2019c03284c7087e30c45f891f1044614a42e38c0f18b6312432985df1209316e2e382c30662040c8348429001e00548e24c159a3201ac032920718ad0eae68c806b00ca0eac62b8c55087a316a1d5cd1907552f860358065181e305421e8c1097bb01ac0328be118d6112463b43ab97ba0eac8fc4c37887a30da5eacbd5087a2f42627cc49087a313a5f0c44324012f760328bdd17c134662268d18814b0c2c0524d1980d6111c6f991f91a320eae0d983aaa42b062c1c383b2a4231cd41c251f9a3f24842909c0ff05820cc43d68f290d6e001403751f9888e47e2908c06b00ca483e63c843f18e1388e2268e22a41b09843fd4f35866a3cd27c2c2bd1f0910761c383e0832f0cc412d830b032e029420e86c70e120a82905c2bb238948260ef91c0a2e745cc7ac5205836606b46be51dd8cba0e02718c7dd0e5e45aa5f2c44f1c61178e03285e3240a47745f252058bc601ac032920918ae481463c5209a4120edc90485e300ca06cc8ee8c82a41301942f19207887e3152902c1b3076d480e1218854a40310fc6375067a0ce1ada2f1c5e323de10ec22391ed01d2039403585791c6947e6226806b1c45178e22385e29c4b1cbc1c245e381d203940358e248bbf178c33385dea3e3039406b91f0a3df01ac801c44d088e37ca712c5791a39352e8f791f9089601ac8ee8e24997b07ec8014caf995e352c0fc8cbc995f07ec0fa8cae8d631ac475251ff8cc6197429651fd8cee1a528fdc47b0c3947e68f791f780ca01ac8ee8c7aa3eb15542bb51f3817612d28f8c1b904a93e967d28468a3df111421e80e901ca01942bc8c72a3db06cc29e51eb87e611a289bc21f226d47a63ee91e78e5e0dfa8f2c2811ea5348e07280d70316095469150038146400c0a64ee98b123ba289ec7311eb141763c3913c9fa30054003905c901f009400c816321c6009400c8163101e20641218fd0a3c708ec0de51e18826477e3ae86b897bb01ac5ee8445089634625eec06b00ca2f7c21e8bdc9a47019c0328d229fef0d9c7fb504f87de413a798cf3106b9477607480e50af1476e3ae8410a3b301946414d2399c2348c5ed806700ca2fb60c68bec9a47019c670806518153386691819103263382691ccf9031e348a374c2a70dd205e28ebc1911af93066033806517f230640c68be49b9f01946344dcba3ae372c2e18dcea3af171c2e28e36a3ab437c3d251d39dba0f948e8c7571005473e0ef820ea39b1cbc1c04815848a20527eec31b06c520667ee88189fa301a40328cf3058a2f62774c6851fa23ba28e5c78f0f49472635e8767088a10840048070a38f186430d85daa38b0cc43fd469f8d3e0a828e1c2fb23830dcc1e651bf845a06940c151bd84b646ee19c82a09fcb3f943c051b9809a0424040443389ba10ca8dbc64b0b3a176a8dac0dd01b619328d9c11704a546c619980f90ec946be13782b083a7150c0e951ad811e023462083c7180d46ae1fe8672832b06540c151a98aaa39ba8d3c335054d469610481669fcf087c09481f5031a3f9a8d1c1090105))) (q (q (ReplayFast.packedGroup 6 0x2e3a332c8eb117e156c285866d0cd213e433289e08c2f164431a86168ccb11dc04c86652173490c92a911c8ccb11cc1688463244642e491d82d10ad2495c85881490bba199292bc6810c663ec434a85e10ffe10643c9852ca173281c5d881490cee42e23a2cbad0c6a1d1292ac2650b792cbe2b48243165b42ec7aa466593ba199450b4745965a2eb480085910e8919961b490010b221a1433249e191d622fc2ad84f905a227845058b2f24a71d04928c74f1d9d27864f0924fa0021d24926c8031ea927864f08b55167d2cbe8008b2ea23b0bec073803696ab052488e4a7396aa29cc2fc8bb4a43b3d8c76748bf8ab6142c338866d0cd213e445f83cca23b19ec85c48bf85ca0b8416888be95e313c425a475194062e8c5c78ecf0cf641bc3a848bf88e6026423b8cdd08c622fc01b911d24860f5c5799223248e2e345ce921d15e1491e9259247140e48744e75247829242c4289924715f1492e50d8c6517612bce9248ba3171e48745794e319c62392a924ca0915f6282c90e89d295f70524858851315f6491e3c6873522d528265108c65176922fe032806b07562424504922b117d28260358069248e19dc2f0868f0fba1f6c3c38e510a261a5c7aa81490c6a2822923c90d18ca2152484c8f5109e319448452458486425684a8e4aa4870a2c2de522b89de117290dceb307013376059922c92eb1f143df4949844a03c2494c277070923ae4948473013212d44079049246648d491d922f246223ac4a484ef0caa486c19585b70cde199c2ca86d5075a14d41d881bf19ba25d44c785ed13192526475880f246a48c404c8473246648bc91d84b52092138c0e484ef0caa486c19585b70cde199c2ca86d5075a14d41d88cdd037e48f44a889490bda2552691c6771a2f18d42c88e270c2d23ae40784b509c6072416884630caa0cac13b88eb1a46488c4ff8d171739348e5018ba31a2f090c89148eb88c623ac911923d1e8e2772475d23d1e8e2782407c4b508e611dc04c83c9078e23ac68b84ef003248c406b806900ce019490d85b70cce0eb429a83b1037e348c4074d1785ca079c846803702360a2c195480f901e204a475c4b508e60b4404c8463245623ac68b522b896a138c0e4847305a2026423184f3211a48f49154d1789e64232689cd1319f215f468b522b908a488c42748eb91ea488c475481980ce01940df8819245549060a4923f1d8a145a91fc24303f936361218d8ca47b0524857c2430b0a42bc0fe523b84d60d0c17d52398292090c67c523788a2177a91ac01f003a0bec07581e8a467036c06c82fb006207a2918c12f02c948b627984b4925311cc23b84ab017202cc49447458e8a185a846c2e103ca03c2494c31f013624a491685bf03920b442319231244627fc8468b22a4632c9c501908d86d242340ff522f868a44c4117802501e148b6168809908c6079c172803711ea488c2df88eaa44718949114929863e16fc494522b9a0a347c2be8d2092530c7418f809b125200c40f382fb068e195a914c513244f198c1c0492982ca24a2911c58b219d24a6898855703920b4404c8463125207a40728225006e450c33a92292446489a914d2270c4a33ec4ee92251435489e67d8a2113c248963478ebf077d24a60e482e103ca03c41299225125224949108854925318944945225908a33ee0a4824319f524a6494884f0292090c67885b319f9488e3f589251e8a1d2c30a86610b160f044ee492582922492910c67720f5487e1218bd0a43b15a490c521b844a094a90cc68321c9472608091c8a363022c8d8505b8202416a3f7c2230fdd411e2649046a06713748194fef85863fba660c6251981029602280a49c47111c71141d38442074a89cc4c922713ffe07d8ffea25b0cfc8964f8382523e0a2a7c4ff0a9d409607d90248fd300ec3f44eaf84da3aba624c4b9189130be1188c2e9823010c6084195844e065288fc625223d46fe09a91bea42f08dc7c747cb81ea1f2a8d1c04d234539361188e4c9cbf0d0c72f51ada35a02fa8d3d1a7240e0302905c487090a00d41fd890705f1481e00f802124030bd40778484a3f3173434f51f78cbe15328f8c1df0ab947be0ef91ed8ab619c41e851bb811a023c84151ad8042014c86b8488a34f036c06e82f5006a1212887ceb50701442e1418316a21305041c2507d83be3132833cec10a99415613182b0a0970dcc1d25003867a0ada7e8c031003a0a4a757c39105693a6e13182b49c4f41f434742a39fa20a8a710c66f0bc1373e2cb85b89b8f03fc34f40c3821e030a34fcfd10d3d360626f82370aed353e13091a69a7b015c0b24cc18816447a659ccb31982353a66ecce118b932f66c18d3d0fc2337263cc68b0b2a176a5f2cbe51d3531be1e8831b1d4131b65a4814913d52f962238be498cb05248584a4b881610245254c35807630d262dc1a508ae46e2627c10920953136281855a9897168401b4c4987e2123c2344c4184d63aba61ac0f5221601ba617c4d723e930962d184790c39305608b825498270ba41914c0f867a0aca606c0210861301607280d7035608141274be186ce39822f1c5cd23750eae2f184470756178c03280670e0b10fc5f842878d8e1c141434bdd89fa14425eac6951ca61a3a5e9c25b24150eae65e83ab076d2f4688485848dbb19042ef43ab9b0247e465e81b90316) (ReplayFast.packedGroup 6 0x65c91192d7244643749298a1a832f065c9699225166d065e59f8a21127a2d945e3908304861d1c3a08d7f1ad63594380874f05020a140ff819707d14b5e91289dd243b48743475253a4a6420a59bc5f3166d4b563ab8ecea5a727bc58a8b5f210e090c2d78d64832f03e40cb489b88e611dc04c81df03ce0f1c52185030032423403480670a3614840ae81b3074623341d58835248a226a466c3ab119923261d588c8a11b146c290853302b9290e0f382e50a06423401b80b3096a148408d8a42a5a319ec83d52978f9e433c7598587252d4b3e018803305f64b36077848aa59703ac07692a6a59308bc1ef4d199a320faa856c79921594b1e0e49082a57b00cc0108162a55b4ab416892bca58b00c40f852b982820e0267ec6630a992ef60148bbc8a9f19942a782d1176e33f459192c325713de67bc868ea58719dc05d84630ace1a3c3ee87e30f321eac85e858103924b0611d8210a57f0b4491152b988c64aec9118b9ca0db18948364b23976e0b4423192bd1646488c5c94b238cee02ec95b868f04ee1f743f28b2306561cbc3ab866306a20e0495c83eaa57b118c959d223177533f6332854f176e4acc67e92bb89fa118c2b391930f361e643c487a70b02144c95cc23b0282438a959c0bb176e2e545dc8bc10cee4acc95bc68f0fba2c8c39792b58cc60dfa959c28114f14ac63418696a13309240784ec98496058a761c1410392084a5dec0e909152ede8f98b3b899a4aaa599c3fd09152c8e3ee87e30f0e1eac84c49e18f3e200434a454f8cca27842a749759d9240022a7c2d108c64ab42a79223166625d459189ff0396420c3a3879f217925d6956854f08c60b449118b33255e48ec74e84fd167627741b489750bbe285a4bac5910cfe25d259dc14908c642da599d2af24763a7416884631726283c59981491eb21ccc3dd85df0c2e2eda2a7d2ad05a2118c5de8b3b164e280c0e590830e8e1e7c2a74b3ba55a2ef4957923b1d3a0b4459d8a191442179c2ef8a1c9677118c7618e9d167e2cdc2f385df16753b0e0e5906b1d86420a5ded2af24763a745dc8bc10bce177c5de52af89b20d1c95351f78fd6433c76091f6a55b495417d80ef2557122c954c3fd0b6d49561399254a54f0bec01a848aa54b19dc951d07324f5153e2a78b8ea543284c0a49228a53f3b2c34b529d89fa1a3c3ee87e50f0e1e643ab851320d64a6e0fa83e6a53308b409a81eaa4531a3c3ee872f0f0e48a294bc66107064a5613b85bca51741e491f4afba51613f457d52938e6245aa85ad0cf0f9e197c85a5291a50e2f02947d2230f82433c50d87dd0cb21a3a946c1c9247d4a2e0a48bc11c622c0a941ca090d1e1f743f287990eae3b3c94152898f16145285bd0b724f54a1e731927a9c6f15bc20f8e36a50b1cb41bf5283942638fc5054b8b8ace15a45c552818b22433a4f0d27513c144365dd84fd07d644348c9527f9c4a1f7293ec243144149ee27e9192a4f31444296843d0afd36362b38d8ca4ef2d445ae89eb0ad2363631a8d8ca4eb1364939c4eb24e3195c18e84b4a4df39447aa525789fa464c3c28510a47328546328baa9753159c5d449e1a4d62782887d0e707d52786332848b07fa16dc17286650916008414989e0a1cb159c5e04d03a44648e45c9914124ad33de3a8910f1a05278623186651d3a122c01483fb07fa00cc010816513c20cac255809905c202cc078832b0166026c17282e105a233dc11d919d079a470c1b283b121ca1d4492b922322822e4a872d0e52473488c8878a0f2282281a887c149221e080a872cd0f0292340e5099141141533de10b82e505c20b4424689d304720f0c1eb82b1076233dc9378cfd97462e6c534c5f514d133de91c92230ce619d467b8a0f1436273c2b390e499ef05241218d0719fe33f467b8cf31a0612f4031843d0662041c36752399a26052450984fd15e5274e17282e105a205a411983cd23860d941d889d3247249be91189ff172649b612185671af948e65018b9b14d2090c1408d6493a7274c911923914363aec4e749d3a472288475d89d293c32784935c31d24d3195425a526793fe2e4c1219141171949965108a190bea26ba931ca21135e17bc50e49e18cca122c1fe82e513c20cac2db925e96ab13ec5aa5261a0e642f292fccfb09154926121914099f7008414949e18cca122c01981eb044a0f1c1e481c9004205941fe83fb05a2118c04d831f095616f44f086730cea1e5e9118cfb13fe1e5c5c94cfb99f642445078a1b20e641aa67dc6fd0df21f7c760906b0d1e2eea4f0c9e1172a280c3cbc1ff0f2e42f24f0c6571f6243dc67d8a1309fa4922332c9e10cc943769118b38948f009c07382fa9487015c19549e188e611dc04c8a4313c202ec10982110ab604cc523801f245a055417d8b1381d60952523d11d02c6092466e4a43813211dc23989e101760b4423181c903ba076466e82fb223a0cec1958277051647cc2778a47244642e459c8a430bf22c4a523d0b9166e2cfc2fa8a46a173420c7648f5299bb009c1328f9d0655278605d82e103be4374108855b02660654334867119ba0f348ce822904aa01a4475c3e103560ea2332c8eb0ab619b428588bf0cca27824bac9750c2d278623b82d10132118c4f090b92446495c5ce925d8cf6496e2b49259a2421a3a92bd223171927861688b27249e)) (q (ReplayFast.packedGroup 6 0x1a3c31387dd16e213ec71b50dd93ee189c947508b8c5641ea838c37321ed404e1218f418ad245f2762c3f509aa1212504c67107991d465048b9d24461d42504ca092446492a71bc7870a2614440a48e371432102c4fd4e378f7a41b43e0862713ed340e31a912e9233077c2ad91ed0a160fec172848501ba03b474580b5042608440aa82548ccb153c8f782579232095c33280ed255519962a78257123223dc6818bbd013238dc1ea866509b2195c6bf84b49c6f3e3c1f0835f0cad36167cb88029aff3cfc2df4d039232153c1e58cdd8cde16da57dc1eb20252bce31287c09233153c12b846312322d645798afb19b933de1b384ff1cc133765ca8ba314062e6c2b3867704863d0c2d68d8495ef159c3128f4095e7153c48c825708c62bdc5794b59844a08a41e74af796462bdc92384fd09f62e9257bc6250fda1fac3e0879f1ca21f7493d8f552472392c57b4af38a9e2c8c12b8af296470dcc1eb83ca95e7118c579865b250524662a7825712320f3c1e8837906e60f84077835f091633ec191491984ae118c0e48cdd03d624643a88afb95f62c8c312926696472e2c7a04afb972e2e745c885670d022c8a48cc4630a9e00c45ac8afb06a20a4c194809b123239a41f286250e9e283c3cc906a96b3282433b92a1253a4992591c6251e85246612181ff12320fa258ac6811e852bee7e88322917f0f2c40cc22f03d5095e2a788bf11ee026423b847323da079c0f289d300ca01ac91580192462095c29a881893a73e7441e82890645246637d874e917f153c8f688bf003248c44e984ab1231274e00c802722dd246612b806b00ca206422e853491ef12ac32a8326917f02642a7847323da07940f384771f3a199441e8323064e099c25583cb069a195a428c36723d120f67ce8037101f02e419347978b1618948d046659f3a43cc078454f8f2e19945db86650f2e153c231880f16464aec95f88ec901f246495d88f68f2f153c3cb880f114e20f48dd908b20ed203e4078857106619dc83891ba901f0234045909102921be47a291bb1172201633b928a8f2f20143cb8b3b0f2e201493a848b07fa35fa3cbc8050f2e1334255926b117d1e5e3cb80b309691e5e4078805177a0b842a7808d01160b4404c846324ea122c07883fb07fa12d418f89d307860f5c33986750f2e214457d88f693a7122c019802102ca2ef404c82e101e2118c58a89d304712c561e6836501160b44231823b1a0633da45fc2e524be0caa407c8050792153c046808b05a2118c93a848b07f60ff433986750f2e246442888f7029242da403c0d921b92016172854f011a022c04c8477117e079c40780b9006e201c40288090292080476290d2901f203c45f489b899a146c282850309151d16970889b259642a49388b59162a4b649678e37255e48ec74e82530a7a1d14266848b006a0fec290819b03660e8c1be86730bbe1a3258ac0db01ba4a9a3a2d27111364b84957923b1d3a2c542ef87449dd305042904e37813209cc1fe911c8e8b118c1689223255e1d1471b9277244629f62fc85ed14f938de9578e9d16c24ab471b8bc4962b4b8444d92cb2152226c9709271255e48ec74e85df255e0b449398265162a3ba42f985ed17853ba659f8bc7176a2f045e4856906d213fc774527385f60cec32b527191364b8495784ef24e12d6644d92e1255e146c282927309152c5658a89ef16b2072c96952e1913635945de92d905ca4b748f980991c924b7e290815709de14f293fd27f0d1d18563308614a5bb0264936ce490a35494e0a980369c6f18d471b4d65913635946b5c2e501322ef496c8e490a42146c929853d02a235aa929c4ef096a0c7c2df4d6585ca026444d8bbd25b239246b2522f8f821ff47aa508d82ba14826b2c89b1aca4b64917851b177a423401992750915423623182d124460b941708099211a00dc29e83fd08e214840a081ad033606c40d992db04720f5c1e186730cea494c34787dd0e5e1e641c0836715fe38fc57c5253943649b45dd522f91363594231851b0f4a48bc12881ad0a4148be17082e525b22ef404c922f24a614f496e848b006e03b41bd8151079a04fc0bd83e0a5bb0b8404c846307fa11c4290819b03624b6c11c83c30ce619d434787dd0fca1e643ab8e3f1d9e282a96dc0f11f3a02cc279811ca5b3008405c92d7891613ac25a526181da0f82929cb590be62ee23d2ca211782090c2b385810f4e1e943cc8e51246b464c919c65b0d3148be27784b5063a02e484680330916489626c86569acb0b9444d8bbd013233747248d649aff16f418f84b49acb226c66e83c905ca2ef41688d7f1ac943760f580dd0066122a6b2cd6508c6488c0e490dd140e283c50d867b24c1437686e82430cee1a3c3ee87e30f321eac85e8581227f15a45d250dd977642f42b38243227d35fe17280990a4204bc6b5d2a9006d359666e893d03922ef404c84630a420504097803707fa19cc33a8d7f1aca48fc12186fd20de35aa6bfcbb9143249245d74d6b978242f42b3913e9acb27bc2f98a2099bb00740108b3783d603b4245489b8132140c23b84730ab6226c0cb80bb03ba076484f8cdd223924f649e908c832f140c2ad8197127b04bc29041978a06156c44d809908e648cc91792352476072423b82d108c612340f4911d211a085c112827304ca450c2de86750862) (q (ReplayFast.packedGroup 6 0x128450e91a10ff22dac764485190a2392a764c9c3175f18b491047f98cee1a3c5d787db0ad21fe250ec91904e212842398b811439389e95f91ee970318949104a1da34228745b5c1df23de156c33883cd068a0bd400f8027124a4674900820e943b46ac4df49fb85a2389c83649258162084476482129233128448c924b02922f1c56882830c5a3e5a48cc4a108c6492c492922305a2189448c492582922b2c31487cf0f12434c5d84909870a0e0433185b10a2923c61a88e688c2708ec1f542718c2647bc25088f104e2280c4dd86291d8a118c3ea87bb08fa280448489ff11d6121426684d9159124264848a048ef719e483d4271894223c41388ab716da18bc5c0427191e2184c76284a108c61dec4758485099a136456489250c521a443ea87030f7611f41388b6a924b2a8c9038ab48ef723c425089fb08c622c455c87ed0ef61a443908b9d05061e5c3198b6f013e129418c84e3124927ee4589220937318cc492c3510cad23c630991ef1d8a128449289b913f6270c31788f1143223ac24284cd09b22b2450e8a210cf241ec51048f18c5e0a0c20587ed0f9e1e2c3d988f10b6926e6250861323de24947628463225e23ac24284cd09b22b244dc920b93fa287c903c62716cd26e64dc91ab8c5248824dcd231137144be250861323de249489789c508c627f44d38a1aa25f47bc47a50dd850643561b3837e934f102c31387ed0f9e488c3bd87b3094e0c1466049258c2612844d3924b17122b443178924a16b0fec8d54f97a4221a424d3c6131d8a12844d388eb090a133426c8ac908c6492c7cb86270faa1eec492905d88fa2b3a7cbcaad170e309e3148b678faa1eec23e4925813e24940e491ec9593489c2ef865718f23bea4d3c6130942269a4f9c4f90392156a4d3c8b112331a443818149251a47b2458c625116109c68f6809f04e123ae01a8021134d11f62c886350c1d09c60e481fe832b27cc90391a71882026490581df042203bc076847d1d16156c1098eb704e219a40b1819511d5184e25089f31232184c5648b6715562e068978b8e96cf0b442319223234e27fc45881df04221a4411d8f969593184c25089f312320b445b38c4105a23b142318ac896cf2adc5b68b9b15560a0c5b34ac9a4462da455990b521aa2e6431985de91bb23743484aab959218b43158aaa95932b243178b80916318a43138aa68c2712844f98919234e31041688ec508c6309c458861314422b445c48bc703be084c317840b0ab605043f684f92511184e8ad9223219e184c50d85870b2218cc0ef905d178922c661384a113e624648d382d108c6499486e88b1143149960ef8213240305045ba50dd88c60b4491190dca0bb1794334855a984f128492589f312320b4482e8ad11712309c5e3505d85a2118c911905c984f0a0c3178b67813e396c18b49f3806200cc9004919a40e246401a89a787fa309a48cc48524aa3a2a484c5f5134d199602a80be894324243328919094227cc5d18a0315c719dc34787bf0fc927ce332891912122b8c4f9923114092b8e332890909422b8c9328b6e95c72d9c57192658c4e497e34887bf8e6a1d5c12183e907d60d941a887bf06fd2b8e9228ae296cf0dcc92f837307d2200c7aa8b66a4bf189c1f48690a4834b54348523da48e0e0a4fac351064524263328919094227d448490a3944219dc34787db1ca23d545054909848624245c4814925262c341b983d107d207243489241093648f24fac6651232428c4fa89fd0c4e1fac7288f55141927d691086270cee1a3c3ed8e511eaa27d2851c4a10cca428a925c14916e9428e12189090292492c31386910e061cd41f4820306ca026c8518382a4970524121929315de05241b983d107d207243c6923f0a261bf4331921a87d31c0c3ab824307a207241f481fea48f198c28a508ba1162862914c62b24410fa604d83e9064d456e31386251705428e13b8328927f043c05f490992120d443df884e87d30d441f448f5a4422346313862513ed1efe13b83228ea314d46dd44a18cca0b943a884a105a246848cc87bf11ea145a3dfc4630f7e2dbc85a8ba08f7f118c3df8627219e196483d47bf91a2145a250c75105ca1efc250893f2342145a5bac677245124260a4915b23d1213e0a4915b24fd128633287510f7e0b9448c91a10942213c28bc0990b6e16fc1fe828b006d12861728b75121207240a486770d1e41ec3ee86fb0f0e080425085169213468448c80990ab619b41fd8909248600da5bac1490486428c2c0856916e948e6121907b0d1e1f743f186fb0f5607fc24f85848f7f1d4433282d11232118c8cc87bf0c4e348c91890b5143d48c631392209a47052494b47bfa3320b4448c84631a4627f45c381490c2e1efc3c490d316ed348e9188d2313f148c60a48d230486428c2c0856916e5489e2ca85b8a3d3090c7bc51a18a16079c2ad516f899a121288ed2270a291d46168866508c61d4488e922316da2e3c315912f8d0241ec5d1511d96d22e6c5c686810c4e41ec5ce50b58c4e4a0282ec14920ba189c85a505d96e2090c71bc56920ba434a3a8c2d10cca246423187511163488c88e81491c6e2e24205862b1162145a71bd15b0d1e1f7439792271c6d4476510908b941627ec5aac67b21151d46332891908c61d445e38baf16aa28623a8c2d121ba05243a8915b20f6) (ReplayFast.packedGroup 6 0x156c0e4907d170223d433b8243212a48e457447bf8cee1efc534c62520f51efe33b85030ab607248d0907d0f7e234483d47bf8cee0dcc281809904861efc34590710ce612142d080e901ba00dc8d6828506560d447bc47bf94d21efc40186911eaa189c5b84a698cee118c16892390cee345c5bf4679a35a0ca4142c50304e3015c2904257850a095c5d1828504ae09c45349199173e19e45ca8af5a0de2ad62b387ff1dd929a6142825717360a1412b8ba3050a095c5344ab18cc6464a557c3571cd11b2e314856721f5095e138828504ae269c2319199155e2e5c5d085670d9643ec3148ab8955f0a1413884630d9646ac55a8ab10ace2e3c3fe87991c7e2aba12bc28504e2095c312846315ea2e5c3f6879f1c7e2e4257bc37307a52bd657b8af496d3026407780ed08e200dc1f0837b07952bd62fa8a6284af09c41428af517262e74910862915664b0c12b461386a2184a57ac46309120fec57a8b68a21b13fc5c84af58c4a2e045cb856721f61fac5d08e5120e23b7457a4b69973a48c45b450fb88fa3c1c5c750b78c5a1f02852cbb51c7e2f02836c7a30ed1391683883e1079619ac53cc2b10bc927263168e628a9f051c2894285850a09c42a78e9d139223ac244848b09d61364564846314f239145e4927b0ace19fc3cf88010d31395692a82f49c8b118c9524a79958a29e45e086770d1e1f943ab8afb86ae0f924e4c46315f639144e4862d254a2b42722cac5175e2f02713c7351c89272695292908a9f09c44e48271050a118c57d854f1ca91e9632a91f28a9f09c423182850f4a389c05d854f065209dc95d8bc10cee4ada72ac463091200d40108e5524f6159c3cf82930fda36962d685af1b4939565bd92291781389e50992a5144133a6315840b19d12bee5dc92a5178d2b0e2048510850b09c41428afb1d3a23ac24584d9091213ac56484631586389c93d85670f3e20045c78acf0c521fb2713cac7184e2efa561c463158536360e482d107a12b0e95291ab0cee2b0c691c635176f39543474afb95f60a125c7c6350cfe1a5257dc27113931b2c4d3d2a909111ed627e8ce88d97095c1388bb68d270d9c3e890a4850b0a1413884630f6a269c27e92a5139218942c5879724461fac1688ec10a8e41ac34981c90d95269e23189a7158e27241418b8e934f2e048d58ac08f6b118c3da89a68d971b2c73049a79162488456389c9134e2df23dac8b1250d0a163d28271050a1ed4138846304ae153c05d919106520d4413b8afb0c4a4a1c5c7c62514f61fac2fb874b141613bc5ad4afb9776443493d823b0f36438c75991088f6b19dc12b854f01760ca413b92b6850b0ee42318afb22b60bf43da9287050a2df257dc67725462e04501d23116f127fe27791f293f7051c5ba49bb84864a4a3d2c9bb03e609c4231924b0f4926ee0f989bb04ae09c474e8463249627ec475848b01ba03b427584d91592094c4ff86290fd63b043a5847d24f62efa4ffcacf1b1a2b1a4fdd24b03e626ec12b827108c605244e4862524461f3c3f587ed05a23acc760870113f60a0c1c18365251a0f424fdd27b158d27265658bbb0c524a1a4dec37307a22c8c0f549bb84e21224019848701da03bc0f9863905a2492c0a484631376348c31390b716f926ee91187b5970645445dd477983921b2e1b283d08c7307ac57d83ce894b1c7c3bc87bb06321294307835109c62792253c52919450a1620587970faa488c31c87b50ef2330425384a3050a43ec07d86ca9233007c7b0483b8ad21a523dec23b07cd12861b386870d5109c62508919137a09c489789bb140618a450284630cee1a3c3ee87bd08fa46645004271923209c430acba30cee496c5c7427188c6128448c89bd04e227ec31491a108e6026441d81df23de156c1688671079a0d1417a801f004e2494078919d07ae084410784ab028218543a787fd07ca0d444e489e58c66195a4e4c697256219dc57a46158e5e1ef430a8380907711cc4ff8a050cee17cc4f284ef214a162c141883b0c520264231872f0f7a43541bf906d0c1e27241b282d10c6612d41e58b230cae04341ea80f093f72acc55b8ab9137619dc4fd91ee937b246425089bd1c4e2e8c31482430d221d5c7b48a6a9c4f12844de86772356090c34787e30f5616042b48b8e94171a443ab873506fe198430789f38c6627be7758656937b2ae433b82430d1e1f8c3d585810ad22aba3cac7ab0f2a1e2c34091ec923312841388919225e02648d08e2713e626f42318a21138a18a43ea87bb08fa466450f49bd8cee1a3c3f187ab0fb61e3c3ee878720f626f431489ef23da282a4dec6770d1e1f8c3d587db0f1e1f743c389b7137a47b627d856924f144be0ef855b0cda19c4821cea10b79389e71385b70b7e077c3378ea09f431d5c7b449f3a49605242508fa1048627cc71b8bb49f43090c0a48e37157d27ce31486910fda1c0c3c581fd13e6144a764c5691659389e27784b50b6e1c1c337922b00d6287625a85b70b7e19b433380552085093608b836301d6093248cca1d094224645e38bb515a21a042b4862d1e85246650e891904e212842318b6b1c4e2714141862508e60264231885524461e5c34887d505a218cc39a87b523da435488f81e513aa10241b989f1079613bc1ea86571f4212d25b5cbb115961a042b486291e85287648c827108e6))))) (q (q (q (ReplayFast.packedGroup 6 0x18e496e852102ae201a31cc1970d96121c244803301da03bc41a84630c720b44505922322b64acc5c18a030ace197a505c1970d96282c2448033006a2ef428b4a0b832e1b2c41a848907f600d4475915b090e03bc17a83fd09b213340768e9d08c62cdc01a8e450faa1eec82e828314152cde5c18bbb0ace399c27f8bb0900f14f4789845c8d97201c4fc86ca943b14840ab853c93f327e412b46cb900e095c41a8197177a02642318b370ce2141424580ef01da13ac6918e490d9628741f092bf0795287631285050916136433884f91d3a118c2f28b671b1a488a365c19704ae141424584d909d6141c33888351d3a1b2c8cc85e51a2d1b2e0cb8835177a02642318a1d0d952d9e3f5906716cd2cde2318b79166e345c31287c10f9e1fac3fe8ec120f22ac43d78283152a42362b38edca0f32c14563828311b9345e5dd8acb1612159c31486831e852cde59d8a3506f22cda5bcc46306e6345c5bc8b371caa1b2c31287cf0faa1fac91187bb1d820b4482e83d1050607243d78cfd16cf2d9c5df46cb97762b2c3658bc49cab1a2c2d08672966f2cdc29084b504120f42403c257106a065c2318e550c4a201c97088190a4205044de87cf0fd63acc760907920df159c8c9865b1e85201e231922305a2206431287cf1d661f043d3906f013214840a09079211a12d40298eff017a036c40383e11d6d423627185670afd41e68b58b04a0df118c91182d120dd41c61418281146141be4de85209dc7014c08680bc9cab065c41a82571caa4b8440c8521028226f47718a1b13762c22771c521137a23dc25a92d9177a35fc1918b6985122da49554d6b9ad6095a72ac835032e118c3d98bbb159618a43f58ec11c7e2ec2723cc41079535962b38f428bcb19b433485e4937b0dcc4de812f07a1345e5de809906e62de45cf8d171c92348e05b84b49a2f12d4681c2090a412e7e1e883cd068a0bd25bcc4cd1136122c1fd92de946b2ef459d88eb166e28d425a848b06e602dc5b44a35967623ac59b84b509160f4405b81db1d15274e0779260906b065c41a848907f6095c51a89d2956b19dc141927e946b189449e49d3832e20d412b848907f614840a083fd08c624f433b86270d1e49fc3ee82770e5e1e642de838115622de241acb8110692066338850713a620641e84a0f8cc61eba4fcd2e111ee47ca422c9f9079d20d60cb883504ae211450792e101764644194835104ee391c1f24a0f832e20d44228257141e42ac3ee87df0f822ad43148ac0941f19dc59d8b37096a433451a484584ae2ef404c884525b24b8447b8677173e283c613d0ab0fbe2ad25cfc4b51afe0c8c13b82891c9214845cdc14124fd21163d98844972b168434585e4966f23ac9668e548bcb0ab42f24ae38d160f8251ac5210282082434783d10fba0d948e64a038c7227e616890ce906b2e0441a49d38ce214142838b3707a524f63e78eb30a4205048ee907a906b065c12b8835091200cc1fe83fb004224f44e9465f8cbe399a4e9c1f3211a146c2908a030ace090c902493d8b7a09dc49e483583e6095c41a8d6515c527067e886388ef31cbc37d84b50a42026c0a083810ef208024dbc66f079524f6290892d828223d633b927e906b07cc23187b3244218a4560824322822af23d9cb3b11d612d424580ef01ba03b472a80bd003a18e23d7ceb31dd20e0a1c5c5f5146907f60a0916a832f095c281855b039241f40fe81970f5e118c8cc920b23320e2c37c87031ca21a443138d03170d1ebe12b850320fa156c30b847308ee065c0fe91a101321ebc46687b28f5f466483e84630f5e27146138a1e8f5f140c29081410ab6072491f82430e061ebc34885810c5215a455f4197832e48823d9c1e51486274a33cd07b094b1f3c32e921a832f18a412b850320fa156c252861703fa466429081410392065c40289c10bda26da0cbc2570a0641f42ad847308ee07948d08099032e274c3df8834894b07f4252825720fa4884313919913f219dc69144a584ae19dc281855b039241e41c541ff9d0a177a0fec25720fa140c2ad88f5125a07fc30b81fd13e217dc4d841fd8a06156c0e4862503f907fe496858b0c4a095c83e81ff0a0623d4231867913fa271414187cf0faa1ecc252911f080e127428d89f10a662f4412289548cf323d433c492d84ae07fc47a8acb0c5241f450d82431e822ec20fec7ed04861c0477481fc91eb07fc3df825720fa211691086250c5226fa3dfc6772439185e49e84ef0a42014c25a438b9dd248fa0ffc7bf071611cc12b85030ab607940e4907d0e8a23dc04c846303fe286c42a861683ff02640ff862524bd07fe121892d1f3a0c9c04d81ff0e023b8a41ac019075624f441a47bf8716095c83e87450f7d20f61b983d507951efe23984770a06156c0f291a120fa2b8c5c08099108a20f400f893d135617e44f547978fca42aa30bcf9d13ca1e5a1c5c257234241f43df915b08c61f3c3f587c11d661cec728874f0c2e19e44ea8a1b10ae3b742b6856906ce1a0c753858b244615ac730838107160f9c19a8127031a091c7944679a2b6490230bd15b0fd61d2c348850308c60dcc30b82d10cf20fa423e8a1e8cf30dcc281868b20e219cc24285a101ba19e474546178fd61d2c9118617219e2f142c390f48f7f095c3df88f4972714cc28e4b7182062f4a47ac2570a06) (ReplayFast.packedGroup 6 0x85285dc1c9041d3c1e85d86988c231844783869aa3db0a0c1ab8314a3bb159c1e881c91e86475632d8548954b159c55251cda3aa160241ac28310692aee2b38abaa35b3b748d5cecb21a926462b38569132118462c58610894b12947a151a784ae15720cac1df032a15728cec1df120e157c8578eb6a2af48bc5c64bdd88122f72897c7d50b16455a870c199033e083a7ecc06b1fb1350e0ef8d429557077c72248b191622aaa744c3f9087133067448cc0a0b714a482d50758cf641d283fc0ed09ed410e09c81849f4309147d086909da73b042a44b69848a45f257ac40509ca3b4c5ee4a8b9d6e157a40ac3d120fe0f32305c8151516182a55ac7c10ffa1a52552c7c10ffa1a6a545c1df225e410c338855f11d6272626b84848c1720545458b6913922de43f687eb1ca21e7c55291550392410c1b9911f0c152a963da87ed0f562e24948856721c127264e48b7915e92a2e40a8a8b154a4882545c815233a2ad45459220956b0dcc33b904303922ad28cec9c915463aae33b8d648c172e2457789bd0d06159c1b385450c161a52545c6771d562a2c317862715253aae27e83670d1e1f7439787d106fe2bb62c3929495172bb43148a8a96db3aac3474aa3954618bc3138ab695472db43148aa2a23f119493d40c1841e084c08580c095eb2e8c57a8b6ea087447c821516988ca4a92839c6910e6a0dfc32e907a956b41cc8aa4aa5956a189c3148aa4a2ab13f48aa4b4b969617b42f78a4c96972d2c2fc8a66a2a30de41e5513f86ce19f41c4511f8cde166c5cf50fb8cee2eda40ac815225e077c85790f5a15a15e2857c0df138542b626884730959429668183ca85d7009c13a82eb01e1422e21885de935f19dc4d7506f812a037c07083e11c55419e04a802d173d20564e48571102a095c7dd48158ae220526bfc183074520564e4853504ae12cc04980b70b6e16fc337859b0b323a846bf8209040e019403381bf0756205476488c0a0bb3db42b290ac9de7287428d4eb789ae15e2722cbbd079a38ce114820e9c570f341e780971a05389604a8097079d369606a80df04aa35126bfcd03006e35ae0ed8b9e9a2f2b1c7b68abe9a070de41bd8036990302540498212977b083c109810b04a92ee696b84b2971f0cec17a49c993922dee281881b20fa077c2af84d7138615e25b3c67722e92bd623289bc941715948568e3e9393272457a8b6714162de65bc86270c522ab25bccad10c5e2e225b3cb6715ea2da68cc8bbf158e3bdc5e04b6795ea27242b3919914161fac7288b67137a2e3c2328b8696cf159c5e4867f1e852bd64e48af49677055c59bc5330a452bd6505922115ea189c3148c2715492bd66138ab5958a18bc5bd4a438cee496251ac4f90cc6269a50cc46521f5282e25985b70b7e19b43378d031d41280e13e837e9253050449449f98bc2177426e84309393026401484d7185e15dc4e1c0eb046e3ada4dec7eb1d8241ba4d7c14122e9269e95c852084d309a4146493d8392153247bc213041e469c2399064906b1f3c3ea8eb30e3e0e0c18b809b22d120660a0823b041d1ece13e90d48ef31f043a2c74f07d518e62b48ef284030c2c1c24029805208040cb87450c72118c5e38b890c5620d231cc7450402065c014848907f6095c31c8bb916f618ac49e4639805212241fd819704ae008401a893d0ace0a4c6d286388e8b00a410089a68a2f38ac719844119010806100819704ae00a43d992d91032145c3bc8a2104861d142908141137a4a4c586477984ae00a43d992d91032145c0cb82010e8a23dc29081410cee18e4347927f0fba0a043bc89ae903327e43d9c201032e00a423188190f6520d63f58ec12149206633b92210c7218b4403caf515891ece56890a513922f1a31cc67715ea2ee2100c0291676095c25a8bbd04024b648f98d7f0a2e35ac2908323137a2da228bcbbd013220641728e4884031ecc3658a348053065c12b907d0402140c2ad81c9234200a428b8bc71712288431587ed0e0248fc0a0814510962684299921f09ca2d9228bd07d0f7e422a014c639100e00d40148516900f026424280e90b7e197e1458289006d18e6281851b0cbe3b1404c88eb090a03a426c86390a6611742df8e9f0cad18e62818521028218e44e1465f899a185e95484848403095c0cb907d2342140c2ad809908ee11cc32f8a0b0c2e2324290851b096a014c01b815d036206b40d9819b06f2140c29084b500a6026c0a081e50392280c2d086730cea08047ce8a43100e0c8a100c83504021bf438187df0d221a3c50c8bc6940707942818ab51f3a290c96d832314061a341344ab5817a036c0868a738c9a195a50cc62d15a1282e28186171192148425a814100a6270e01b859b0b7a201e13b8a731eaa38943fe465f84ae140c2ad819720fa185c46488070a42050427181c90cbe466485788359432270c55a8a20900f11cc23b8099148623da32fc2570a0614840a0819720fa156c30b88c9013211cc0f284f301e2226c27184772342197c29e81590366066c01b82eb11ee280c41a880694070aa41ea83a2906b498c121921f252618b45494807978e2f0c2f68b5e8cbf140c290907d0ab6185c46491a10cbe056401b86cb8b3616da32fd07d2342057431cc2850b7d121e2b3913e832f065c365848907f6008401a8487099a03745de8e9d04ae)) (q (ReplayFast.packedGroup 6 0x2fde60b8bf70326349260bc18d031e305a581cae70c4e2c0a57acb7915ea159c8908f430cba19fc8a28bc8a4b30d1417d4af5955a2b1c55c926115e907662df901b24b20c8414480af017601540ec9199012616dc33685990a42054c94e52a99c923bca953c5031de54a965638b3519ea2f0257acaf5154107660ec92a525251cc6398837ea54b406c05a80af0176466404985b70b7e19bc2cc859b063e0c841e881db25394a8e0338036a2471a6476e9122a543126c910529798ba37741608dbaa527406c0ca52658c66187a55dc6811575496e1a482b2a4b301543655231869a19320ecc5bf00aa0764365c6cb0519434634190d0a26f14a489b4ecb9c3632de2b392588f3b1e7438f831298a33b2c7a94b11996e2bea464c5972186188c1329264917b11dc25641d98b6e165c2cd928d016a02ec04981d9252200dc46483ab119a48c445e41d98b6e165c2cd86670cde19b494680b5015e02ec8cc91a3012612242df827706424a5c29a81d9253a2c4427b80ef01da0acc1ef9292962314d432b8be50c660d2c588925b18a2295294ece8b006e13dc0738a72a52f40c42198656a52743841d88deca523142c0ee92911392157a948c5590ab612140ee8e8aa51f43547c590d0a51b16642db4cb7996e1d3a945d1ab02a6076c09f820f03423912944d10d144d4a1e2f78a9c8493075c1eb824902fa08e2941ca5509ca298267ac2d5215d27e633489f896232f548558cf516214a06345925f0ce549e62b48b30a4ef18bc18c527586ae0c4a939c27d1ea549c61d48139827219ca933c0db01b20f7a886d2670bf249c2870d10d075a0edc09a90e0a4e317b4516526b9542499e56785f114614996311864505e5497e1ba925ea4c70f6c6f652618ace2b1a92fc377006d36be26884f698a331446d782cd1871314616182c518a121861d5886086970d2c159525b8ace2d6a0ecc5710abe07642bc84df09a2195a1acc33906b12f5633b8bd4a427018490952598ad22eaa462c5ef118947b62b891ed0af1481e59f8635167947b60ec8249041d4776328832283ab07540a78249041928de2b38a36a357392401b81530a39469e0be81bea33b2ca45908405162d455e05d84b0986b317461a8cd696232c442b78b0ea24719fc585512196522cd45908af5162d1cee39d87fe8d1319dc344511981ba03b412a510d86ee0e9284cc24b213133de11483de988b33dc6d682c5188942be4ba8f52a0f346ac95850678e623d4a7adc41f1c013a86285855a9aff0edc6bf4cf785860b346164b81920e47c4284848496f713f44034b6b83be157a560c6690a352aee33f8bb295670edc1d149c381b603641f049bd8d023d6a4d7c46516ed259619f83e0924b1a2c2ee45e58816179247bc7352569201e76987ea8ff31a046b586948d131a043418afc8c17474434b46078d0215bc27f91190d2917962048b4485d713f488641958c16065417587f9178d0bae2f281950c161a2417583730ce2181c403881982ae1482303d2210c522acc5488abd158213ec95286070d25201e91086291522283c4b246898bca1a245bd880724421792344c5e50d124884403c6290cee2aec92c46898c1606540ef86890c522acc55e90b10f5f2064764468983be2e7c0138689079a0f5c1ea919d09f20f4430581950fda455c3c585130282083c47b823b124a47c2344c7af16f617940ca860b0d111ebe30581950bca270c344d2210c522a4455e8ac11d42392a2f2c1950c162daa0cac5e5032a1a241b28671135e1482344c1950d1217943389255137a2b420cac1950d1219dc8338baf100d1a265c0858b0c4a17941b987af152a2afc34482eb19ee2b1a3d7c1950c4a17941b2867105061ebc3e7506785d61792625c59f18953d6e728856f0d313ba60ef83cc9d4315bc8904d6b9eb614ba68bc37f039229a633185488bcb29a461385e4962b18b44de4ac5a1763db255bc1050d9d29a62f28677156e2c545348ac4962b18b483d4ab78bca19dc0ef92210b5e448c40c927e941f091484a49c383be205485791a6937b0a0c41a87ce924b158c8be48359d663ba41c245e5906a15040ca92550f9e1fac760856723ba0b442f281c91a2e152414184f9141d17963e087fd245e1a642f28abe906b065492a8b7b245e2eaa308c567177506560ca860b16d62f1a28ac4630959065692a8515032a2adc92a86910e6a18441b28373240e41e43f58ec122aa07244de8aa50c1a20d2308cab724aa06543f587c10ffa3b0430881c922aa3d545d54611832a49541e882d10f821ff47aa8bab0ace3d0c2f2c65d1069065692a82eb032a14563e087fd1eaa2afa175c6712339065692a86910e42077c1e882d1032a47b4543419583be0f445cf801f24aa2adc3e7878905d606540608563028242c45bb840b1e86196c28a42eba4aa419c6b581df079a0f441688b9f003e009c1398c411d4224944e183d705d611cc2af91f10ac639fc26d86110bca18d458a8bb29387419c0ef88151386065c2ae52558c5a1894568523f8ace455476b8edca473159c4cc521f848a3eb255bcab7245e2e4290dc3c70759484608384e6a4170a0c8395207a1ba2c3283cc62d20f1417623587590d851a4e33e869287bb0f7482e504b89ea195a55bc62d0c4a2ada723c3731c8e412a902c68109fe15bc88c86989ad700c46b55201816e) (q (ReplayFast.packedGroup 6 0x1d0458850a183963db2837c14922d52e4e0ab8b92a09b04ac09085129f730d9c5ac4fa189c6116a47fc5690ace23fa7b9c56912193c9629989388d530da43544eef86de0e22765c37321093ad63c38ea49d3324dc2de4e91a1120ba44db4e718ca20caa711c5d70695359e0c68d669b4b02ec25940a581f2029238ac3310e29366602f8f248d47023435145e38b9a3a642f14d678436305a694c44b008201c23ebc1912392111474687d700260014826430f80a23b82100c30f04010c468878f58861f0c3c188874484031f043e7874f1d6608041f54d098afe42cc34c4cc38b3e10c2040c04f010131be7778eb51eb12d660a2917496670d048944b2784861602589cd1518ba063c69a47e19ace342466187e11a5129ce04980990965291e04a80990abd2906711920e925b24cc81884ac918b03641258d9890c319bc33383a68cbf1bc435c453f8cee2aea23ec68b0bc10776681886083b3466429f847d03b2197c7d0828903ba230c14592a8918732040ab8da48cbf077423e865f06e62bd43d285bf0b6e09dc145866d0b322184290892d11992186724928b006d1e962cd82890b71197e23e901b03b214fc2df8a410b6e0a2c14483270b3241bc8bb82e1243514fe43088cc84af48ec12b85dc87bb04cc10941dda332077212bc6410c920bea0eec47d03b2077412b83dd1f42197c14487a50a7d0f7623e81d90b7e197c1ee8327164e13cc12a81d70452084c1e6813122250f7618d8b591829095e0ee83b708fa076412b8fa10512197c88c83dd0a7f0c9c80d82fb01b62c4a0f8c22503e10f7623e828b010a0bf40ec81f30636451c328901b0c2e0f7212bc1dd076e11f40ec81f3203616fc12b832705c214fc32fc215042204bc889453fa2323ccc53942578516021417e831b228e19441ee825709ae185a1eec53f1baa381c6dd8cd718ba384419a82610c1a3ee20eec1d908fa197c46688c307ba3e8480d828905162314193809705f603bc25985b70b322ccc01b81dd029e084a461c65f031611f417e81d9118a0c9c195914f04ca291c29a88c31ce209dc0e4847d0a6a0b8c9648e151e8e4672523c47d03b22314193914f0cbe062c17e85351186077c1e385711d95231632f88cd031611f417e81d903e616fc13b901b148214d44624a4185120a2c2db866f0b322bd463748c5918a29047b981c91e8d197e0c5847d05fa076432f83dd1f420a2c1448e91064e025c8a784b3096a133429a88c30b6e16642cb8b33148e4282593d1570cae2c9c30c8fb09d234acc32f4c3589d646521eec18b08fa0bf40ec901b0a6a16fc145828921c20c9c04b914f11864a341ee48c383e6084c1088f731d224a5c61a43dd8392077c0ed8571006e00a41d588c107ba230a870c2fd03e61954462915704ae30bc7b9465f831611f417e81d903e6197c7d0828b051214d480d8e71064e0d7c8a388c507623dcc04a92c90b6e19bc333859921c24a8c1d64e71a24a0bec06d80ef068e13dc32b465f831611f417e81d903e6406c29a85bf0516197c46283271bba453c6dd82c3186a020c8da81150cad2316738914718ba30d41628dba8cbf11f40ec85bf05120a2c80d83b11ee60dcc04a81db118a0c9c8a783c70b6e199c2cc83ad00ce197a462c5b70b3231bc430c3ab118a218290dcf5107c208a41084c6f9a0600dc0ed8c6ea2ef00dc0ed8e2a9f430ca419585bd06be166c2cb82fa8cbf0dcc57a865f06e62bd419485bd05ca453c33686671f4200dc0ed814f1f653e861b9815500b206d40d1921b04193386194832b06be0bea5f6c5691e6d2f6e94f8f52862b0b5418a4b1f99c2302c5f68bda96230da41de4a41967a2c5c2f88a48943b0b4496348eb84fa2c4244dc5050a4111f68cc847c8d3718bc3148b1e8947190430f447d8946076480d847d096612d4475889b1772140c50e447da03606542518a4124d62de423e85030a4205040ab8fa10d3645dc3a74fa194923e844b9447d96f2489459f8a4916422cd413e846508f9499632e8698a44b1a6c8a2c7c10e9d1a6e57d83690d353c9e17f900099930b449324af5812a025c1e844a3a332128c664901b032a076493585bf096609dc231847d95ea18a43f587cf0e963acc23e8f5316792bd65438b11167d1a6e5249145150d128e664901b16f21f3c75987c10ffa46640ca84a3219a16fc13b8af50ab2158c34d8f53240d2bd657a92a48947406c6648b79032a4aac07780ed07be128c13b8f270a6a3852793d1652339128e664901b16f2118c25181d9255603bc0ca906305ee4892251cab9155a2a8420284e51e4e128a912c5350609443696282f297a318bc2728bd09ba346d432b4d9983e208426cac577185e333611b83cc99934664520d01b1992065485587e50eae1f6c72887dd0e5e16fc13b8a40999344349439288964f13ac91243059992374466683051b312c965928635164d290657d8f531eaa2902664cd9505fe0c2c6644d9599860c046ca52b7a06a15727b9c2111ee6084a95ac0d501c20d8a959c1d924d14abe32a84b0a55b158c5214ea183ba3a82955c8eb0909418e0779062a53b0cec17952618a7e0ed46f6507f81b241fa890c22d03051c2e075870aa0c703741b14fff808e3ffa692c26505f1338e116813503012fde0189062935f2eac4d78bb497c72fdc6828be30322338a60bc12102e5) (ReplayFast.packedGroup 6 0x37c0158189013202541cf847d0cda15844914bcd98060fcc2608c210b82037c0158bcd08d21dc479c8709084610fc0c48387073e353c6184bcd87e613042e080df005602540c48bcd0e1e1dac211843f1802150c6394bcd870e0e7c6a78bfb0a8630e2382cc0317f202645fa83f3012a2f9c263854301262f342e0870508d2125c5f84705898e1dc479c8705084530ce03180fb1e75308e07180df0af13086498801b005a220414982811841300e6118c57180630cc523857b81c6037c2bd4c3381c2037c334866d0bc230cc630528781c2037c619c39307c1300e04a8c03013230ca937c59d1285308e611926b926231d62f588809867157463a8922984721e4070801b005a0acc61982bf0526308a1bec03500660df2912c4f90a41486e31387c0a41f0c7419f83d1045e03c2901d1f905ca42928fcc03703ce38aa802c59700660ba41bd9089200a0f4426c81e7090547b604b8099200947861748c130652043405f460b8c160f9a1d5c3ab07cd47661a6861ea3af3ed40e14e7b8aaa39ea0bac12102e94756330837e8efb1df440251c98d6e01ba8dec0b3065546763be8074a32b1d843ad517f820234a28b9c0290ab1458631991fca2b30a0c4ce5153828e28128a4c18100620ae2890c68b075927d616889f48aa30fec2a8848aa2270e941d4823324e2060a887c2e507a12cce26f8b32a16711ec8f84ccd84623332693c21f04320884693504d804e007c8524d6b8d0235ac34c4d4789fe4582251c59d09450a1e82682871a8d245e2558053122d424e09781330ab541b63209050a09b07ec6a3503d9bce171c6d85039899247e27abc04107e2125c8f08e2f81ea01ca6e6c34705f5372626784369b2f3d5c7214d059a0a0b2415f8dac9a0b365c1618d908d2b159c7288ec123aa1a5267fccff1b92170c6e64cff8b8e17147174ceb99d6326a672cce5191d33ce7fc8021010533be6508cef03ee3412675ccff03ee33aa672cce503ee33ca6a3ccb903ea32aa2f1c2610992178a143c1f91a8d09a60288268808b0114185828701493fb68bf80f09f430b3403b4f8b807e01c27b9cc5d032234d21cdc2b705660e6c1374f3d825205ca795c129039d3c8e8a182f29db708bc1e3903c98eb31ec2a18c749d5f15040f54e1787e613042114dc7807601c20c3c235030d371608a90389b1701442db82929a93089c12a4d418ace27a21a1c26b06860ac2697d05500a2036c7894bbd977a089c1074d21826a4482686c11104a9341e26a83f5087131a62e291bd0e1e1ee42fd4c19801e00543fd4c058c5218fa5f9d06d0c7d0e3602f80610719140637386a50a02305a553c0ff1e6201ca514caad145217bc2fa8aa923322a9a5f4c4b909cd2f8e7c590d487fb19b42ad855f07fa27225b3d1530d31247e2ce85dc921b055c8f646b18d6242aa47fc06d188923e60338e2b026a00da472c683251d23362a18d5491830cc46e348b78d06352476e48a9978e21f63158b8890ab0bbc17081949083089404a81191e55029e1f984c100c6024410f86d90da21dcc79e86c508d20b6c0e580a68da70174369465f807a048c0fa80fd039e197c03848299d5e10e4744803507360ad240ec11500ca08dc791480d8b3a10e2404c097068603c2402c4c107e610823fcc1230432073a139c2f705e609cc30e456b84463fb2297c5970c3d0eae859874e86ab3d648ac90d280b703fc03940198032497402d42058ebe104a074c59d2111039685587e50eae3b6202dc205003242ac3f2875700b63b6440e405ba1561f943ab83ab11822024035806900ce019402d818b0a6623945ba81430296290c2b6856b07ce43ec1f2824706663ca43b28f390d7601c45f4913917e50066486801906aa03a407285791ee6062c07280d700ce095460c82451a0e063c6934019804a00641aa818b02c605740a080e901ca15e429788b71eb249bc396452fa0fa247c4de8eda8a271a046a48f5486ab08144148355028242c428943559052081407480e50af20eac07380e500d601947b9880d119a1a0429988f91d9214bc10d82470ff20d541c391ad23a60f8468482bb0662385c4548c6886ab233429988f909f61a04406887d1eaa34243fe87ff10061e1c3c9875707ca0d54826852d097636623fcc06900ca371461c8d0d070e00f40388143229114be27d868100d601a403380650a5e1fe45fc8d2f1a7e1e4426485cd01fa1e1c8278ea48a27443c47c4205900a42ac3ed8e511eaa201485587dd0f0e19dc10280e901ca15e406b806700ca290c47f884b11ca215440e8be3028e093c8b9851303e613e442048558756230485587e30f5601ac0338065037e08ec7d08584900b081407480e50af2243403380650ad247646a08d21031e20a40df823b165908160a08205100a15a452190b111f12016102814111ca2dd44864205840a23fc52180e901ca15e48ec80d700ce21544148d410322201242ac0e901ca15e4707815701d203942bc81ab16cd201612a8d8a840b03a40728579100a4764281855b00ce290c6028855212608146a088290322362a602c1f31c1e30145b3d2031b15201628180e901ca15e42ad81c9028215a45b3880512192d9e281856910820da45b38f72a21f14cc4664dc581ce039403483e11b8922a625d87f09083210448388a8a1c334dc8eb8c5ea107187c1689082a167)))) (q (q (ReplayFast.packedGroup 6 0x3892184c0230bf2058c0b285b50c1e189c38888c70612237a388d22704ee1b367a987350f2d183e8f69199126916d6910802282c7008c2f781650b4e12640b185ed10c60c2443384650c4e164401680e10b820acc0718099005e1fac3a5860f0c6610e467f4165804605942fa917110b6179c2da920a8c130a0c67a45b5812e18943168893094622420b2c1650b6a1c1445745b590ea006c016829311d60b5c446416590ea006c016829301c20354049809705620ec4682832906c5058e2da81630c12025400d802b02ca024c10846098046206c366881b0b6a050453988d923da246c31385bf04ee3e5a0b1c5b502c60504011860902ae2f9c5ba88e88b6b16d406f80d51902094a304c0df01aa094a2dac5b500461824366c9150bea21ba304c5b523da246c0118093012a083442187111952182496889008b6b16d48cc802301260254106881b0d9a492c011886b0bde23ca366c023105e17bc42645b58126025410680231016206c01185b502921b3233cc6770d2d16d62da87111952206c01186090cf21b3647785f510d519e63f687cf0f163acc8698909120516d601180970b6a128c49585f510f518c67258ebf1c850f4e2329222861313bc1e942d9996633ba0b1c2d90056006c0b1881b0ef607cc0ae8711061229cc406449990f647b443a43098ef60514011801b005607cc0ae82d90e2232a406a80930ea608fc33c8c8b0612126440886310d9a1f2c7898bd89023006c01685a70b5e0a4c6784753828a1d4c011480d8046025c40f881708ca209c8f6880c8e2302640498095197e1c446a681fb19611dee16c80230126025440891ed14e6208410688531072189c839877b04ee489c426482185b200ac00d8d4502b9204616c8d450046202e42485f5105d058e16c8023012600ac00d809502c60834408880b16ea20fa406c8210946179c412480b812a0b64049801b0056058c10688110a7233ba3a9c7111952182433c47118132024c04a8cbf19d917fe8b2885e8b6b249c01143e3876e0e9a1eccd851db90b6606f80d504a9008e16c881b12460f6416c802307c6238c40d892301c600bc2da8931233210e22dac62b0132025c3e087eb0ffa3b042da8943094624ec310867f21b516d66a3891087c70f4c01180e3005e13bc21843d98aca24421e9c099012612ba16cc02305b2038c017880d0bc10b665f3894311fa248c2b384fd14e6399c47142d78126025c194427f8cd619bc2ed40d3807617fc71787b90d81029e6b881911a61027616282cd0596363a011c881014e250c04e82c500ba038c07080df0046035404c80930112025c04a827f1fda034c45d8ce707b236ac6ab8cc71b8634b46e082d905ae03d401d821f02520b3e260918081a7027413f82cf0046037c07180d501c23fb404b809507a2182c06942cf8046037c07180d501c23fb44408363076223fa13fc09d012e025413f8af71176220416582cd0f6109fe07080df012e025480c40a7812e47b449885eb094624ea04ec0e1005a0b3c38882b31276220404e80a71a0a024c00d8097005a0f4a04ec27f013a0b3c49d88810be2233c8f687051176250c01680e10566025c1f1922b05aa238c2da88968e23027404b80950e22404445d47118e2209fc8f6888106a20b3c070893b005a0acc3a98db5057e1ec67fa8f528ea7038c07085c30b8e19346df471191020b3c13f80d501c20d8c49d85f1119e47b44a1802d0566029c91588e30b6b189c0498097065215ee13b9164814f0354049801b012a39dc7f4820d10b2029c2e38ca719ca07d40fc8cb4859f09fc9138277013a165423e857b06a20a6444082cf0e221d4c1f2457b8036024c04b802d244e0f4e193828c813b02741e980e301c2037c01180d51fda19442ef43d387a602721f1cc3d0b8e30a21e9d2b501a7024c04b88a312762204343829b06ce0ca41c4827717c5029e6578cea813b027407080df07c1027613f91ed0132024c0448097012a0f4c40589431c4a339c45d8c6117fe30ec5e78c63188e2fbc16b82d505b203e426083f3043e04a405380d31e22119437a809d039d0f4e71288bb0046037c07180d501c23fb41dc83d312760ec481e43d381aa006c789802301be038c0708fed0bbe18cc1f18fe9036237b213fc57b04fe24c463a893b1146038c07080df0046035404c8093012e02547f688810bbe18cc25189430d0618942c5860b07c20f4c45d83e325620dbc7f487fd1bd2379c6d88d59199e1ec415f8545179a16d2305c66b1c410f8e451868301c2037c049809507c6182c11d820d195a2162571cc8d0b62326213fc931012e22042f5893b094609fc07080df0e0a0f7a13fc943110224c40498097012a2bdc45d908f15c60c9444b835704fe0b546c94ae381c20354049802d19c20d8a2bdc57b24d624ea382c097012a40422f0c099012e188a2bdc0e101be30845718be70af61c1460185e10b3a170404c80930112025c04a8943122214ac2948c7d17ae302462184c107e6183410f8c850ba230e419a8c331a1117862f08c21250e2f9c2bd89230ace317a5f3c099012a308c2ae470581c6037c2bc8704979b0fcc260843f092e3e9421147059842026404b80950e0a2ff461f8beb1886150c5f347058e0a308406f802b179a062404c839518b12f366108be701be00ac5e6846503120e7c937847c97cf) (ReplayFast.packedGroup 6 0x2fbe3f88191190e24561198c9690eb132425f84c51936327c64e886388a23a123f8cc8b0f9308a464b42b78a52109a016c38701b203ac15882b7005a325a3b6c653192517f61c382b08b773bec1eb91248adb017419c85c50ff61eb400391c8894f01ac01180f1220e0cb41a4833f1922323c649808f04c22fbc15080ff238a1c3c2fe87c9089e401c64f860d10ea3272192c339058a136c26784d51946327c64e844f020215b43b6402d84d6098c1a485a10b762b8c48a83630649009e1358c9104c6323401680270fe2175c43184a719351fc61358c9104c6323401a802d004e204464d85291946137c73f82370fe23ef44a8811c98070cdc652832f1926218c3f848c78046325c60188c71921300e19783371926329408d84d31f312ffe1c384bb02022ffc35b8f1505462fec64742a3888e0b142e382a297ff1114080818b1f4201dc7c58c93058a3234647826317fd30060c581711942086c0dc8c8a97ff040419e818b09760acc2e0904f19312ff664a8bfb8726325a2ffc5ff19410e6648182cb191a32541cc8efa897312e41f8846a97f332345718c6897e3113464c4bef8046171c2e28c9b1fb63292374c00b001a1ba21acc4c506b1218e04785d71936018c07980dd01b2036c06a8bef179604540888a2b193e322c64984bb065e0bfc16488631e052fbe2eb8c9b01e600fc22382cb00e61afc5f78729192604e619782ff06b904de09b813897df046c64f803f089e240c2e082770d7e1edc165844f15c617ea3f8c11b193e2fbc07981131796046c64f811719161fc464780db17f2326c5f882b297f3045c64581131796046c64f80f301ba03643eb852917eb15e46514bf1806a037421c4bef897212ec5f5cc9d1a0e326a3f8c08f03220cd415e8f850fe20e1c5f4c4bd097e2f8e64b8ca3242e32920c0c181190d0b6e19782ff1f9a0b6a48cc52912311c9e1118221043a321c6448c8b1a021c9c5e54bd98ec222cc72b8e4119361704223842697af11446504bcf846e15e25e6cc951eea323257bc455194128ae032811301e128060cf8c9493730cc419a8c931f4e32424a8c4d30af125161fc8e6a926b445c16fc4bb097a326c16f8ca292630fd4735492b80823262493cc950732321a48fc57d1945218e10d8219190e32244318d2090cf40dc624472791fa018c6498107058e00fc03986b71e2a1c9c647833104b621bc14f8ca5070e137c26c8ca3193a44d4111822110ce321a393c8fd1926041c163803f00e61afc39486b70ec21c9c2e0891f194a137c26c8ca3193a20142948c87194206844749148923f324c16381070666453c1ae82ff1921246e0889117179623f4163803f120524660c48c86922b09ac1318328864b32446468c93064a0bfc1648a2a922310c406e8082894f39fc253481d898e2074651490984523052481c10100e5240665081b711ff0edc64a48fd887a3262479c2ff1f7d23be1a48c9691d30e6464a47278e4e1f3246fc91901051c6e19b871a91b30ba4014855189ae1542463c34311670e4c64a48af9d0a326a451c08f2419224e1c3889199223d44644488d842e087481a8ca29103328443dc1bb192921be08383390582111481c47b980a2325c26487b9194621bc6458e81194121be081821d10f1207626084bb193a327c04c881c8f7308dc3919035193d17f606285c505863cd438787c90bfa18043068c9d10de3a722fec5c505860cc480384cb194608dc3dc826119220d142fe841d05491ee62e282c306620a842fec70f0f72290c2fe48798b8a0b0c1988879011e02340068c9119123fbc15083c7068a0bf438782f70f92180431f4879866201843fd86d71e06096413087a305fa324431f90eb1d6218041e18b9e902f1714411881690df085c4dc84e310ea445c6458219043a21ba43ac4d500d6171416191071922098479a8fef1e2a0bfc35b8c8d1932414c7eb8bca90df328c2aa8c889047000c0068f0a8edb024425c8f9e85bf08ac26d8578819b123464b84d7018a033410b923107be180430c83b909ce324416f877e8e471c8c16182c90e5732546478c8d1eea325a391c7230b86110c19981070976018c1ae872708461da479c87b70f4617ec2fe9047180a42dc3f587fd0e96208c3b2856d1dd91c9e1f78c988e47170c221833309761c9c391872b1e721db43c190ef084e411c90883ed07e615a4300848d193a2724651486b992a069c6504867a1da3222431c1a31929217e2e683ef099210a242dd0c716212166057821490a72bec8738a02909b0a1c67c484982023f9440f484382063e2241fc3ef21dd20e625d901e905f137471185d7006a10e2413c1211b31209600f80be904303d47b7481f891e2fa240bc339058a3e7a408c4dd087120365d985f514e11c6638c84e69017333401447978c82247a009c01308411dee3bd82c5057e307a3bdcd91059630b23a9c3d1045e0f2a388c951028e2802307c2450c1d1a5e13b8c128c1f090c4a245778aee2f9c07845ff837637122c0c13b03d102762ff809d0b0217fc04e8c1c8c0b045404045ff85920b2c15f8c2a8b030b0c60d44998c5e0c5a184c4ff0a5905961228d190b01058e0a492471d8d008e011816502c6169c184849910f2489c13b85b50cee217c8578f530e5a394434b86050bfd0c260b28163061216d48cc88b28b6b038406f870507c2)) (q (ReplayFast.packedGroup 6 0x2340648c9b00be074c25b84d909be134c36c8c9d1946327c3b583f30a5223f421046d7903a325c1c386d711d1207664986d7094e323c0648c9b0522321c012802b004e325c45184b709762074078911717961f4c64548a3992616ec2628ca50522321c10f808d0192326c0e9811f004e3d242948ca310f3137c2bc46d790f213162538c8f0522321c10f808d0192326c0e985cd09921b5c57b8c93098a2f2c4518c9695ef17ec36bcc9711d2032464d84c9094e323c2e68291190e087c046805f03a6047c012802b004e0e1c3f786d70db23d243fb8f090ed614a416182a71946324c00a8fa90846110c64f47ef8192326c1488c87023e0094015802701e610940788c9f09a2133465187ef1939129e0188c9706920e5645982b081932bdc5e583950b8203241c38291190e074c0198025005630e46478c9717d20314111821b043e05ac6518c8b1912136c7a8912d1922324c13082c105423c5435b84a697d3032461c8c8f192e2bdc5e58be9072a17041c381d3004e228c1f04c3b90463e7a451c33f068a324c64885bb0582228a61cc0c9070e00c45fcc8ef05612bde57b8033003a24425f4c0c9070e2fe45f48c9e97c712f45f14c31a42e325a5fcc033096e2fe260dc0250056306a1cac033072a10e260dd00f192d2fae02084251092139c64e848d2351205e1e38c90872b03241c38291190e00cc01880ef096e136c26784dd0572328c64f8ca5191e088c212839508691bae0c88c8a872b10ec57b8817179503261488c8700be074c01980c9096e136c26a84cf1946327464f82230122109436c8783072a10d421d881f19310e5606484db19460a4464384b70446133c64f8425023e074c26a8c9d012232846cc818b085a14f2064c0330862306c74686bd15ee2f2c0648c8f072a324c8298c98872b00c40138beb067a0e52064caf71796306c74686bd0dd63c2421d81d300b630c464980c917d530c621d81d3058a30c4039405b8582016c618c007053d306e1488c871862088c60d8ca29863325c21d8291190e074c08f8033004a00ac0b88af708722f2c2e08ca1032211446458c9f225a109416f8c31191e30ce2eb865698630b1441187f697d717ec5f54bf997ae10c25f5c291190e074c08f80250056009c07887d9145603cc08b8c9f1796322c0c8821b02e2366474680030d7a113c038439597f632942eb82b285230e541488879994a1ee61a68c9685230e5414887b7992617ee19f8c9685230a4464788ef07290a461618290898b16ec2e68bd3191a1c8c3dc8c9e894f01dc21d8430852316ec0e98033003a00c425384bf099213145f58c9f193632742e08ff9126210ec64c8bcb20a62fe435f87290f6e0d7414885fa894f129c64b85bb10f1129e1ca80ef01b604d464480250056009c06782210432328c6458c971cfe24048968349194a2f2c6498c8f0582129c64d886f193e1c9465044a7804e129a615cc9d0b82341a614c8fd20722f2a1cacc97004e0f841ca8c949843009c16182c5192628ac5e54c1f8ab6122a60ec0250056009c079842501e2134c64f4beb899213145f54c1b804e15e2236c5d30bb219ca0e9c1d3065a00c41588bfd03a505e60bc8e8f1009074e1968025005600c40138c8f06620cd46498c911836074c7ce82f483a7325c60d81d3179e328a0e9cc8f066a324419c8ca50c3232743008c97183a0f1c64483b9004a26e464f80d1023e150c0e986f70ee6446c2364c1d991e009c64b83352152324260dcc8f192e0cb401383df0672329426c8c9d09be328c01289b9193e0cd46488c97023e0ee41e38c890a86074c37b8773189232624dcc339194a009c26989b89403088c110821d190e32246458135004e28040c143258b8a0c92606c60d192130260138965192d2fee25f84c9098a327c64d8c9d01321f6202dc2c100b52fbe0c58254923f0d34474c02707c121ee1a08f4c8e4b068439247f1811e0bfc78147c9889632623b6ce8d0d7a17fe6948c98884b040408284248adb10f4806417388763f8464c4027804e327c3e48c8b192e08dc48f4027804e2f2c2ff8c94804f009c07e87f0804f009c64782c50ada326c2238c970eda05cc78680768adb2fbc2b6476d845208cc6458191190d15b64748c9d0122009c64782c510f6328c5fd82170ada32943b6870d19311db60138c8f00c2085c35b913506621db240bc2c50672205a5fdc87b122b328c2638c9b09863274474cbd71d0916ee08180ff084b322c4808bca82e7085c119822f046e321c8808c6b1945009e48a8026805b194c64f4027804e2ff45fd40278fe2321c6508bcb11d203f40c8802d194a10941318c8d007e01bc35b86e3192e085c1178027220205ca016cbcb032203f410b8875005a30240018005007e36646468333066e325c64985bb192130265f788e901fa00b47ca8c89045e325a602c0ed01b21154606808297f7036407582b1003e2fea474cbfd01d60ac400f80d911d22fee4408f1295c70ec464a48e9979603ac1658c8d192a2fec82a442581d60acc7118c9b05620e1c2e0821701b232842128ae31796111c43d8ca3098e23a46438529056e05de747817695c73c4c028922715c62572212c0eb056205f464384250a52328c43dc237192d109607582b102fa321c1c382b30b82085c0bb86ed1d1a1dac35e887b1796111c03a80090849) (q (ReplayFast.packedGroup 6 0xcf477d8c8d052201ca19ec42117960fcc066876b0d8202442238027057a1074353807501fa062c60a8c8a864b10845e584471932108c020876b0d82240a153c00f09aa10bc64e82a700723a2c1568c08854f10845e5833d0046009c3ec8c9f089e0a9a151c2a3052f0a5c647426f84de0aca039c4211796111c01f84b7001e009c82f8073193a1adc26b87611946109c15b892712310a8e02d8ca50046009c0e9c2a31f4603c464881d31e6a3c5435b842117962fc42108bcb125601ca151c33908422f2c25b82a307320c9464d4399888e1a7a151c42105222f2a02dc023004e0d0407880270046016c64f84211796136464e84dd19363e4c3b586c10ed23c2425b844f084a0d041518c8f083a0e640388c87031615ae60a86ea883b10844958bca854710845e580270546107464b44c5804e15f45fa44a786661d92211c4bb087a3f7a210c88111fd0e861a88ca509be328c0318425096e098c1358c8d19220cbc3f880ef004e0af43934395992616ec26e84d5194a3274159826304d6323464882c922290af61118926854f212464c42a5889e32646838041193a0a5c64982cd10910a5e5fe9002852303f46458291194206e464a4291804e03f464580f304a9074e2dd87b682df0cf41ca413b865643aa066c44721dd032610e9134810b009448a405b823621ea012c027096e15e2007c0c919361314644800f098e13046518c2f1939003e2628c890522321c0e9811f004a00ac013800f194605bc14b82a5194a207426f80f100b6327c88b8fb7022a322c6498bcb032230da02dc05b010a322a02dc2a7052e0a94652881d001e328c09d816f094e323c0648c9b0522321c02f81d3004a00ac4808b3311fa2f2c6498ff1019a1da43b58f090d82016c0b58076819b032464d84a7191e23f40158025054a32940078ca31666324c1538901179623042e08291190e074c02f816f052e04ec40e8ff109be13146448033100a108464e80150aaa033424142a7854a32942538c8f001e328c012802b010a322c4808b3317960b046494085852e0a94652881d001e328c09d816f094e323c0648c9b0522321c02f81d3023e007410d87d71e521d945e5818b1e720212152c00f19460a5c09d816f098a32240648c9b0522321c0e9811f003a00940158027054a324c7db8c9f054e322c10d87d7179628ac08984d71e2632740c580911e510a9e1538297001e328c01284c519120a946498fb7193e05bc2538c8f03a6032464d85cd0056240489488fd1796135c8319139057a32743b48c8d0f460c6c606863e854f0a5c0078ca3004a131464482a519263edc64f80c91936129c64785cd027605bc1488c8703a61b5c10d8c8b120230a2152c0c91936129c64785cd001e328c14b813b02de0a4464381d3004a00ac16186d70436322c4809057179621bc64f429782de129c64780c919361ee465285cd192e0cfc1a28c9319220b0c79a870f0ed6217c64c416f801e328c0b784250b76327c60d8c9282df032464d8291190e129c647800f19461314644811f004a00ac14b821b02de322c4808173179604f46528c9d0b9a0fcc1529057193e21bc3e68c930ece44a4746911918023252152c0ef1f790a5e2538c8f0192326c64b8297067e0d141a68c931922329404782610b9a0b0c8e24297852e0e1c4748c96852f032464d84a7191e003c6518297054a329440e84df0b8e074c2538c8f005630843fb42a5852e129c647800f1946131464480c919360a44643805f03a6047c01285cd054a1d946cc87f71e721c240c582c3054e324c00a825b1f6e108c6468c9f088a3a7c5e542a5801e328c2628c89004a00ac0138091193a135c2aa8e9501e10a5e0078ca3098a322401380ef052e02448fa8c9c852f0a5c64980db094e323c1488c8700be074c08f801d0eca3664384818b054a32941a38c911e0a0b047898bca854b032464d81d30b9a0b0c1524297894e323c0648c9b0522321c02f81d306820cec6528c910b9a023c14b8d4e82e7137c7de413d89ae39ea09dc0250056009c079842501e2134464f400f806205cc6478c97069217f40b98c8f192e0d241488c870446032464d8529098a322409e813b03a6047c018856b0dda1dac36c8f49011e02440078c91193a10a41e385c124760ae430d83a10ce51b6601887ef0bf71704159417382e6228c64b417382e6324c0648c9b0db232942e685fb0522321c111852903a6047c3f786e91e91228e0b98c930bf6009c20e46d982e6324c1a086d9103b131464480330062023c0488c911146327236cc17319260d0460e8291190e088c0648c9b0a52074c08f8f49070e247c64b41738522321c11180c9193614a402f81d3023e00742dd881d17962fa46528af71e521b640c5876b010b05cc0424af78062023c0488c91193a2bdc30c8dcc97d316ec1488c870446032464d852903a6173416186d695ef131464483c7192d20762dd8291190e088c0648c9b0a52131464481d3006600c416086d70b9a329440e808f0122324464e83471147136430c82fb03ce122a40ec291190e074c1118c950192326c294811f1e5248547a446d7a0d2306421444c58dae13146528291190e087c04680c91936074c08f80250056009c1a08c1d103a03c4515811702362f2c6458c9f032212ec89b8d9919460e1c618481d898a32941488c87043e) (ReplayFast.packedGroup 6 0xe001838715c5000e0068c8f0302321c2108bcb0016322c0c88003004a03cc007800519260cbc0038c91192e326c13584471f42004435b8f17191100160068c8f000606046438025192e00146488c03191a098c0b74005992e003464780050302321c2108bcb0016322c0c8802501e6003c135801119123e5401c803f191a0c6c1464011a2622164875400d8016322c012800301ae26e464f80dd0989001601280dd01b603540028c21191d00160028c968017000c01281171926325c1978c91066632941988c8f01a2060464384211796001c64d800b0d6e2f6429481731945002e01281171926001c64d8003192e0cc4647891b1799001e0018c97065e32441998ca50662323c4598e56800700940018935000610840038025010a0472003c0070006009406d802702362fec5f18c9e800f000c0678181190e009407980dd01b603542108bcb070e2ff46478007022e322c0c88c210021001e001838717fa323c00384e3004a108416f811c800f0604643802508422f2c64f91170236322c3e98c928007325c0038c8f00060016459842117963bf41658c8c8007001c6478c970006062c64a8393075d000e0c08c87000a0af4002806b0d7e1ca435b87610302321c10f8c89192e001c647800302f2324c005839d001a326c0168c8d00b63244135813a80b700940798138805b009488b80db04c632642fd8422801b009488b8181190e088c651821f191210845e582a520b211b2005c025000a01ac35b87130302321c10f8c89192e001c647800302f2324c06d80271ea232445e6825d05b5001664b8007191e000c0c08c87004a03cc2108bcb00ba3c6c002803f1b3232341c3805a80070604643802501e6036c2108bcb004e023c04680cb0006002c6488c8900de0f1c35b86e31ffa05c2003c02d0302321c01284211796001c0c88c8b222e003435b82a2801b325c2108bcb0302321c003802d004a03cc02e8f15001a1eb40b5821f1e0a322464883c724cd0036047808d001a32446448e1f053d001e0e98c93005a325c0c08c87004a036c2108bcb004e0a9c003821f0446086c6448ca31916445c03586b70d823c543c18077193621bc6529217070e0f7c782881680ef00940c08c870436322c88b82231946087c644802d08422f2c03b8beb193101de0128181190e086c645911708421f245e5406b804a0604643821b191601ac88b400783a6324c0168181190e009407980dd08422f2c02e87ad0eca3c6c90986b70e12001c03b82a10876107c2e0843719350a9e0c08c87004a03cc2108bcb011e02340658c911912387c00841d3805a325c0c08c87004a03cc2108bcb022e322c10d8011070e05e4047808d112105e60c08c87004a045c645821b01e610845e5805d12563c6a016cc970302321c01280f308422f2c02e82c11926046c08b8c9f1916064410d802d0f5a1adc0bc402d8302321c01281171916086c2108bcb0322023c0468893005905e6012806b81e610842ff8bca80b7098c5fc402d804a046c64f8181190e03cc2108bcb00161db40b8402582f2326c012802d09b62804651402d82f2326c2108bcb005a016c64782c1192e009c035910719220cc42dd81d30d6e1afc78a87291e6a0d7447985c105fa323477c843883a7074c64f8421179600b402d8c8f05820a8e1518c98804b074c64f802502f2326c016805b191e0cc42108bcb058216ec64c804108961b4c411809118550a8e020844b1205074e0e98179193601ac267802700461ee407841d3854605e464d82a703a50af610d8c8a83a7074c64e8ca502f2326c267802700d6325c8838c910c1a016c6478025005a0cc42108bcb0582459c79a42a78b823722151c17917ae326a0e9c1791936341c02d81d3246e32820e9c179115d00966508179193601ac0138875194a009465184bd0986327c64e84511e5a19244994181801e009c435818282d70e1c0078027031605ac0c0417982f2327c0e98ca1001e009c4468c8b0522321c1118ca3052f13447de42918342060a0e9c02d00b6323c198842117960b042dd82910b820e6426381d2852300b402d8c8f08422f2c16085c7088e1ddc46087f303a70094651417980b6323c2108bcb005a0b0419884bb0b7611142e3869e80b723bc034802700b6327c7968c9d03a605e464d41d380b6327c0348027099e074a0bcc05b193e01a40138179194613440e9c02301e105e602d8c9f00d200b42108bcb004e008c07884d3194a170c1998a010fe9016e034802d06a210845e5802700460b3422780f103a60e5464d8723194a0e8426f84d90572328c64e8387057a249c2948179100a00143b586c100b5074e01684e306a2074c6198c9a83a717042108bcb089e00b42dd80270e46329426f84d9194632747c9876b0d8215f47d08bef1915039e306871a805b00b4649407386763f72033c3431df60ca202dc445120500b601685c1052e00b401180270b8a171c6528c9b06823f62016c4211796016c0348c8f058a21dc2108bcb00b601a464782c500e600b40338c8708422f2c013856b102500b6345806b00d2182c03383a90bbe326c2108bcb17fe00b2039c05b192e039c474405b88422f2c02d82c505961caa02dc05b194a008c013807303a6323a039c2a300b6329401184211796009c7cc84b7054e326c1928c9f099a13444638c9d1946)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c03282af0006128c1e58ce106c63fe432b40039222007c1c38f190376068c0da81af0bae20a48d182150a46019491382fd0656195425a87e1000632f42d88c6d08923862001c0031a3e10bc68d4aad9222007c236839110c30ac4077843090533104742905080cb014413180650106036c57b913a8f4738d42218e3a856f1274023843d07de108c8ca841282ef088c2948177056d07de6be8cd903ee35821a5cbb121622e72070c1cb24090196571816904c601445a78e9b0566496c06d8f1300ca06ec430406584c62d3c1a5914f1d36014415980db1e260a4c297818b01de03841c3925b181e2b8c0b4806510c23ebc6c58599213a20a408f8e1d08b20acc07780eb24b6453c277916f0af22ab470d822309961e8c0b886ed0ed62bc40818de30eda3782578cd870eda360a571c26315c62bc457b826300a2019474d82b302f60a4c070909d1b1521864308d8a95e3098c5e3845715ee098c5784bc784c62bdc131925b1a712e9e437851e96d719cc285c50b0a1200da5a7c26315ef014414985951b152b8e0288f1301b644ec1318ae30ba2362a571caf71a5e014478980db15c644ea57bc0511e26036c89d82630ba6362a578cc0f0696195a571c26318f20a4a556c08f0122375a53ec07709b2422234bc05505250cd61a8869685bb08fc4f1426184c20cd416e4a6981ba03642bc4a658b4a0b9c30f4a4b85d20c9a500c1491f2d27e60f3850b027d000619880ff00022a9a4dcc0ff059a3cc4829498d9c96394c95849518052425a49fc93f1362179c4d6493f8bd617d450f493587b6340c40a492b8cda187248fc441123d249e047832f0ec9247e80680412339246e335866f0bb9246605d8bb8922b24545c1862f15952456316862b1559240e92a8acb0c522f1a480c62d0c5628a247fc51b0cda16f247ec2770e6123ce1bb8fb291df19fc2b386988c37186c1f348e9833e094239fc73f1e9d237e4f685ef1345109e2b38426918f136424148918f421e7c3a48801112123060fb8002916722cc2db48b7817212c2459d09d115f0a2c2df44278396109a451c8a3028a454a451c98f02922552449cf671621224693283bc911b090c8be4881a0da471c25145fb86de17ec76e45838292160a32cc3b70cb121ee13b8f4690ef19fc5ed4583848644f224fc203093e160a12bc66f0cd619c48a18256904338e471d8cdf1906124c410487589fe1594296486f82a2056401b46bf82321afa223c219088d21ae11b8950856f131c15b483b8d0220ea18ac6290629217e25f92108feb00c43fa47f38cda1fca42cc4c123d51f2622887c88dd314cc374456d897615b2089c11311bd002e0d8800a8e4b089c3924291844e0a4241fc0931f35208e07a8dc6903b00ec7174809867e33da3fcc1f50ff101a60348808867b082c19e42a188ae0a82187c065061d1c561648714902f135c6ca48139dda448a407c37724e11fde3158cc08feb007494847f38a1227e23f8c62d22150d6603083588fdf0dd472a41978c02065a3ebc5f314f91f4e0568af08f9b0fdc29047c9899e3cca3dcc569169d1ede02b8ee08f6b087c79e47a3856a0acc1c3832d1b311e162aa8e828ee70d1c30c90808edb10fc41f42df8cce19bc16f476982b6054c62543af8fda1ed43cf83af0a8d1cae1f38f6321551ca62bf854709c61452393c5691a111c8e94685b70cda166c290909f24a51c4e2b486ea87930f244078d028e2315a47a1451382da144a387cea91c9d1c261158e928a270dbc28946f78a062e4a375c24307b11ba60ac851e8db3453c1e546d78d020f948e886988da7072c40346c9828242ea35fc4d3001d1aae8b086568d4f0ae472083ca814f029c6294319813e396c18c469f8b3a168417d465f8c5e1f021bec37d07f119661d383a9069209ba31fcd691a56064461642b986920ae2248c4ff0922126c2a387851d49186e76a838889cf12ec27345ff8b0e19648bc861e8bfb016c33690c88bf722dc3fe88030e5e1d043ab8f5907ce3f9c1de45cd90061a62152c063054916ee00885dc8ad7140c41a44c5851e3df414944a79f86188a217c449085d125625d87d6888f064c32f402d8b2e016c6e7919b04ca015418f802c884f3bb43fe87410f3229a41de41ef83d207bc1188558884b10942138a5a886f0fe4218442f893a16c45a0442794ca10942028a50884b292c53244218e2205240a2898c882b0b2c2d8807523be105220ec4cd09050ebe24784951e6d0e861088053041d0e6602b805504250b3e04882ce872b3ec491883ca86bb04bc0f5434180a624fa19ec10b064b014c05f42df87f210d216dc56723990b065be862f158d0af601a82f305f20d1c61242a78b4a016a152c83f09921aaa151c04701ee07dc88881ce854306c4302429f85d20ca20e9c625225d060683684a31cde471a074c64101d105e6322900a82e7015c02881c282df00cc010815c82d7026426b9126827715a45d3413986e60e9a08ec0fd2295035e3348671074d034669083a6819f3dcc6bd40cb86e602164838b6b199a3ada03bc2e90c4501ae1cb83e080b711ec311402d817a036c0878ead05e9009e7248520804b12b4259810f0179004633786670749003e1a6912a801b040c253400b809e40aa004c4bd01f6124c2a181cf0dee1bd43b986c908d200240514007820a40a2002c47520a1) (ReplayFast.packedGroup 6 0x20841c8830507f225e2182c68b0bb6167421289ef09d60c124f7d0ab0fca1d5c4f743058d16176c2ce84250a6a37b429d882107220ab4157802309e603c432a83050d2e27ec91d469786461a5c19349fb89e6167401483cd03c2301c05c8c1a860b167429a828f1882368c70a89fb0b62468c1828e1b0ad22af2212c5351c2a10942fa85f916a22d7c5a092d092f342ac3f2875712ef3fe44f7482183161a2c01185df123617741d68e850cda167c0bd81a3086e3fe42ac8c1b01de037432b836305fa319c70a89fb089a01543dc88208a774ab41db853b12f21d0c509868b1bda0e741cf8d3512ee0fe45a44977876e383c85587e50eae37fc2948ed912ed2d267428ff90959284e34585df12363a141fc84371ff20e9406e865722ae4112468cb75029223448aa8a128e8709446bd860f0bea17e43a149fb9c2a319c8a68da292f30edc6fc84250bea17e44bc89fb16912d064218627168131ce45887c098db19dc2b38b6c98d71edc290497792ee17cc4c94c638c8e10b42ef4c61846e03c262bc7bd239d1ac633d907b0b5a1ac25ccc671213e2fc2587c1530f6d2b5e2b7867b1ca21e3c8fe85c310e90c663178318942f4b241ef8cf7046e07142ad807b0a15275e156847c921b18cc87d490782fa03c23dfd25d140d1cfe5cc924b142d1c467aa8b5083fb072490240798fb639443ee872f03be3b742b189070ce23ba440a81fd00f117ee1b78ae10bf627c4375856916ad17ee1b78b1715c22d842fd8b4d0e2218ac312862d168a2d94550868716b6140c39f847b218209148ab84d1121a25fa343d08d0ace1ff41ec91d3235a1d0412382811f12390a2fdc7110c5618943168b4516ca2a8405d87bf16b611ec8368b630d0e13e427d85fb21811efe91f856703924b041ec47118d061c445ab46a386ce19f48468d650ffa16bc8f3436f8d460dbc3df90ab1486275c3ed87e518ae1d5c7678d4086df1a8c3df867d0d1e1f943ab8ad70316275c767836e93af49144eb4ad787b649823dfc7bf138d1cae240861c8d472b5c351872a8f73159c3dc472ba4ba2c3a351c1f301ca0dbe1b78e4b243226343958ebb0fba1f9426587410eae390c1de83e5065e1a8a2fdc5630bf5316605d821095af497456b4c579ca23d1476e856318ae3d3a39fc3d90e7e158c62bc1c918991a8e08186a298970d0c0ff4c478c9646dc26a905098874a641d64c3f8aca45f261ec4db086d2d762f78b5c987318945b24c339a62314c6f78deb1a1e379c01e905a9863036c7394c29985230ae6158493091e3342615cdf5093a334a614ccd51c0a125c6fb41f183e2084a610d0d522d609dc0a08612944f0a0c5134c1d97e20ea2309d0e30c2617625decce3177901e61178e328033006403c4b6b80322daa285c0190a152e9e00c8ba68f6f00643db486f803221ba459c019116524d600c89348ed300643b446bf80321afa391c0190e450f2600c83c8894f0064253416b803205aa60dc019189505e600c817898330064796400f8032003a013c019004d303e00c920e981b00649014c0980324a02601c01923f1300600c909c97ff00649364bfd80324292420c01910812cce00c8b3297f700648bb4bf9803242620eec01903b92fd600c91aa97e3006492f4bef8032340a5f5c0191c552fa600c8fa297c700648834bd9803244b25ebc0191f392f3600c90649797006473f40f1803203c201bc019006d2f1e00c8e48940318b45004b4f92924222387c5650e1d28061418a0096871574284916e908718ac3128b428e8709144bc44a1850216241b384a125091a1e2c483690d0e12848c287c50e5a1d34312874323ca43541f283e710860eea462c0b1118924f605d8da50426118c49e4a9f8c5a189454f4b4781760ca257bc5f50bce294a578c09b0419067600c90c903ca430423d8ead09e606740bc82ef0c412bb600c90c903ce430423d83c7094e188473f84f315c702b425849b785d226dc03b4aad80a614822f2cb4d0bca2d824f3c673129300647e1492595ae279c8378b4687f702bc52543dd85ca02ec1ee83fb09650f7600c9177006e0f1c1ee4911803247bc48382e50a1507c60f882149183006405d83290bb20d7c1b090e3042601e4275915708ea135c23988c100523382460c03105ca07c2430c2ad124904de09b8182909b0fbc20848298c561f3a3f0c62722c51f0e6b18da10afa3672356c4fb0f8517c62a084828bb302ec19545d7818a01c22bbd1fb0cda4302286c2f107a110be17490c5079e19bc1b982371f1e42220e6c1cd11610a1e143842f178a17dc5b1442f8be217ac5b0428794aa2a042f48a84839b187431183471e45067627584f30aed04e62cd82630b71044e1b4872f1ea62bb43e8400388620374735808309b603b4077800302721ab40018e6b086203bc06e80ed09b604e42eb86570106013c01c801d2346044c032818b0bae3a1415686570862136c07680dd01de41b4913855d04a6418c1948ce123860ee41b9839f08da1434287819d1a4e344c1438123029a24140e64287850e2304426419d895e32ac6ad8d51085e357209cc5d70cae020c027801d02260ab48d180651d0a41b42ec9227027207ac84b8535095e37e466b8e0b085e367a09cc657042a0d8c0ce832919c20f1c09c4079812a2522001c911003e218455686711222007c78c80792346)) (q (ReplayFast.packedGroup 6 0xa41ef83a7030600740968026809f19dc027847c80b32c7c4c8404f809e000c00883b700b20e7c15786770d160e1c01180c3042e08a41178c4d026e176c33680cf08ae14840a083291a6e317c6fd8d611afa438408e4329a4fe41ec2d78486819f31341948f2f019e264470743298cda147a11cc66d0ed2148209bc45308a2033c4c88d3718be37ec6b0811d1af9016634580230f2e177448d866d0b420ea46908233030604b402c86571ed62f5c5cf4059a46e147a027c003002219dc1db868b004608e415683750cae016413f85db074e19b42ce859f1a42307c3478fbb0fba31cc5eb817f006e1174027852080b3008c345800300220edc11c83750cae0d4415686770856174c09b80d90e160e440e68c050652128c039831d00b2122c0a083a706ca45d2194c0030022008c156842b0ba60e4434583b707fa034491d848b01ae14843f380530651122e33b80111a4231345218991048a3de21c8cbc718110736230804f0a4504de011868b000600441db8239055a0dd421585d307fa0abc32b867701e22f5c09b83a701ae0dcc2c08f23189a44141c881cd20f50ff65cc8673074e2f1c6908137044e0e821bac3b700221a2c27183fd04fe0e9c6908c4d06e90ff600183b708a237b211cc68b0b7500469568010818713b427a80f080230d3c0088003018608e41cf8393055a0abc345802309de13b427a835907fa1674320848b03010ff696484e3004643ec1ba863307fa122e50b84510bb511f617c8656847308e41a7446d8d5e1a3a1f1c48b09590e4632b810d09690d8e1b18ba48493191c21684e08473000c00886770d1e1f8c3d584ef09da030c157802309ea03c40be868b09c609241ba82ad07c61674320906d0bb611446f683910ce6155c69d823887c748ec33b868f0fca1d5c91083e511620d4434b43758cee0dd41d1c56916d90dd66368b6d090e0d8e2fa8a6c8493000c27680c3055e008c27a80f109de138c008868b06e609241b181e507990d8e0c083cd039219dc34787dd0f322db45c588d12441030e061834f84ae19dc17cc68f0fca1d5c77541a3874a068c1d64257921a195a0ccc1b903420ea2061c90d0d161e5c011800318c613d4061835909de004433b92370bba177c33685a108a63b142ac825703322f6419f836317ae469c0a08a4316ea2e2a12bc3450d3d030e00184f518c6004434580230186177c3058649120e0eb2061c00309de1a2c3cb867701860dcc1ba891b04ae194c0ccc6970a9d030e00184ef0d161e5c228845309ea0044631867700460e941d6817b02fa066407886490bba168460d80c317ae153a061c32d069e030c17c82fd08f9030e42a82e1018601a614780588023000c345801109da191c2168c630bb614e41d1401180d214e400883910ba1004629c80690022000c1f183a3179e1a2c23643e380d20abc00880030d16008c27a8bcf01e208d41f1406980222f3c2bc823515650046001868b0a7200442768647085a318c1d185da802301a429c80030d160edc008880f0f2d004629c83b700d2000c008880f901e20bc22c480f9c16383c01186571bda2f642be8d7a8747174c22c40118a720edc0348e0b1c1e1a2c00885dd101e192488983730afa35ec67b83a3044e35fa008cdbb1c1e1a2c336866f0b3e00441d48d210466357c60f81831c0e15847e8812d0a8626446cf8d15028e0afc531454f916241ea23ecc671c2a26e46ef435987aa25da034c00309ea13bc29c868b076e0d642ce84a30c8241b43cb818100d2176c4988df908fa174462e868b042e0abc1c386731cb2357c6f6839f19ee34d46bd80cf023b04a408e447d86e607941eb83cc86b319dc34787dd0f0e14e41db8e0f000613d4277843b0d16008c421835908fa0abc078854f0ba30e746f6454f8a720edc707867309f239645a189910a9e2e2a23ec4f509de10ec34585c10046177423e8dbb0c92194c2298ec501e2377462e8c451c0e085c07f8331098630ea1acc5c10cde167c8b78e0709860d6491d85d30ba237546ff8e11066e18345f98e1686b31a2c2e083a5075236ec69082331f92357c7b590a91c2208846ee83591ba9210e3458843055e03444bbc3d701e1210e1b983a507520f5481347439f961172001c90d00050c162828abc82ef16844bc4003800605dc338891b04fe0e741c88e85060a136c28ec5710af21096118855e860b425c1828dee82ef000c3458023084a05dc156851d0a7a1d0c26d897690432d044218b5e8e871a2c0bb82ad16911476011851d1426136c4ec451d80460edc3a1851d187a176a28ec66d0ed21472212c0030d16008c4108425055a25dc742909713b52d26011843712ef176c336859f12ed109685587e50eae1a2c2124abd90de148a509c02312f2176c21889fb8a0a146a410c0030a7a208449c830493b70c1452149d98bb625e6336859f174d25de437852090430edc29e8e0e8a7727642b789da88db0edc1d38235026d000e486800287f3055490043058f7217cc24341c389621564056850a81a30dcc06883cc80074ab400141778bbe177426d8cc2800714d429d818b0d1617041c390ab0fca1d5c1828a43084a0abc1ce839f072634d40018dff0a5205dc2fc85f314dd000e74283f9086e11b400180dd01da070c0e283df1cfa47c412944258bbe17742cf8976860b14d429d868b1bda) (q (ReplayFast.packedGroup 6 0x6fa17cc72d0e6e3a9a03cd19900061a2403c82f90d1e1f6c728871085f301e42e081bf837e17e40f640798bea17cc52680030be617d4519836f0d121a3c3ee87db0e5e394417c8edd00f21ee217cc5f300061ac4492426985aa18c20f6d0ab0fb6394476e898d09961f943ab87370fba1cbc43990d521a244fc84a83e504362dc20dfc003147217e456d41af800628cc2f98a388347015402b821482fb2fe410a417b8d6a20ea09cce9d08b1033e5418a5d14ee45a45334083803a16fc94680230b6e19b43338c6a80f71f0490d8629145100260a985208007000c011807b02fa00242db928d0cda199c58785208013000c80d839f027205f413b807b03e6000c04180cf0046337429c83b702f6065445987a5051600cc08f87f503b62fec210857107a2357c1a283d71c0e383c7bd82210186335c0048e0a82f7008c0d188b300661fd40bd41a391ea488455186cd028e1a6c4b1413980f6020c59d8003203605f413b807b073e000c04180cf0046337409c88b300661fd40a7817b03b60f447bd821282f719dc34787e30f5605ec34787dd0f0e1cbc3ed86cd20f60dfc33181a309362c6c58c8ad71639068e2888b25034505ee2bf8c6d0ad21b3459541398cee065483d86cd0d3628942f78a9680f70e7c001807b027216dc336866702f60e8c290417b99ba196209cc07b073e14e40df407b8106000c03d81098a6604e203dc39f0006020c084817d0cee01ec077913b01ba033c33280ed004633742db866d0cce16640d781ed116605ec09f83ad07be0f1c17c832683db13b483182690cae06ce408845c80f70e7c0018083021205f427685b70b32153c03d828b08ba418c408865682fb16fc00141098106008c001817d116605ec019801d073e033c66e85b7203616fc3368667021212140d7813f03660eb4918822f03da2f5c825835883670e6c0d980db017d07b611781ed1dce15620d9d14f228e0c9a0d7c1b3035e117a0bec00301060e7c0be8557004633742db85bf0cda199c2cc8bf7061e117c21c81a708ba13d41ac86d90759155e0018083019e406c2df82770cee1a3c83d87dd15461cbc4278f530d3626d20bec39f0006008c0418cdd0cee033c2db901b0b7e19b433385990212121413b8bf71d120c3c0be845d0af2138c27a855706b2391a2abd0490ac21a3c83d87dd0fc61cbc3d58f530afe14ec4278aa28a9f008c084817b1801068e8558bd50fba352c5c54173817a3cfc6e840cf82e616dc333866d09de466466e8659034614e406784608347008c5ef8723074505ce2db86670cda406c27785bf233233740b9846108b201940d18269096a0c8432b84dd246105ce2db84ef0b7e46640118173021206ec28fd22b0917341c25641738b6e166c2cc84ef233205ec0d280372456015468384ae8107020c1cf800303b219dc34781730fc61eac24585ef16a60b644f6448b93460b6452743a3825a057402b85be82e719dc2fc85ed02e60e8c5384421939200a21d4c665064d05ce2fc85ed09ca297209cd28d004616dc336859b174d042633781088107020c09c839f000607641db800305be05ca1d3c3a70bde17e44bd43a792ae17b44af42dfa19a146a084c667021106fe1db817384a2058468a8d7b084217bc3074139810614f2084c3a902720e9a041c0030b6e16fc13b847d0a6a19dc0118173180205ec5cd81bf0106042491642d98ad22c9a0b9c39f000616dc16f866d203616fc23e85350cee062c0ec805700aa01441458a4102e606fc474817d05b243d42b842d98a6a122c3dc9299190638b466f8b6d05b24092245c5590ab600a482441bfa1561f943ab87bd037d05ce0288057004605cc0e3817d1862094c75e83a51ba111f601183fda51a2f7c2db859b10dd0e9627984eb01e104e609c925a873f4664001439d81ba03b412943938282315a1bac62b0c4a2e120b4c4fb0ad235ac8588f07028205a48f143298c561f0216dc5af0e610b2e3e08ed10ef21ff427183510d55000e33b80030c662eda001c00313dd09262f385f501ca257a0e2c68f0fc61eac0e28249048a16120e2c2ad0b0905fe5b6817f0ad207120bfc56902fd0ab6121893e800719dc001817709de138c13982ad055f179c2fa862b14b90ab61d181c484e709cc96881c484e74b440bf424992ba17bc4cd41c594de17bc5d641c196fe17bc52d417f8bce20320bbc7d715ee1f5c5ae8a50826f09cc310407d98a60b2c6cd40698d160e941d382af02fe1f1a027c2db12b5004628186728007000c008804f00fa2434299868b004601a40be8229026e05dc0e68861049104de299868b004604dc1ce8393038a07044a2807b02a2306c2ed41378a66008c09b40698a660ab401180c30cae0ca403484588653008c29982ad0186195c6318a2b08c10ab63458023055e04de0bb85dc80fb000c008804f0a66008c09b864f00fa05f4156845880fb000c008804f026e193c32386490a66008c078807d08c10ab6215882f224219c43748bf08493176c2158390826f013c00180110a661a2c01182490006013c0088137055a14cc011842b157909260bb85da80d30ab4157842b085a174c4378bd7107e28ac0348390826f1a2c01185dd123619b41d686e902f6306a08ecf2f08b9033e7e584b4809f24349568003076e00443458023009e03bc07684ed085a311c124827f172a) (ReplayFast.packedGroup 6 0xa4c2628ea304c6082491b8522838f193c32a802304720c8c19582e105ca02d40fb80c280b301ec03c807300060ec432a84ed09ea13bc8cc802305960d0c17082e5038e3f44149805100ae0a146228058838f008c27a84ef05960d0c276832b1a0a0d0405f8c4f21ae007402cc571038e183c128818500b235f20e3c53323ae071a1ffc02907362fbc666434f978e09fc0ae802684ff14cc28d41f7804607745e3842b07fe09fc40540cf932207dc704894b129a11944a94073819e01e403989ff00f50abe01487850b09070615781c10c4e29fc2f78bc2858b000c1ed8db105863762067c0cf069d09b602b820c83db0d0c158826d0ea507561a182b104c60c8a0bfc0230ea6075c18e81ed17b20842073c657004601ec5eb835f0b820bf40018343056209b401a82590ea612141ed8deb1bd237c46e984bf01cd033e327807b02fe1e94001807900e6008c459803309da12141d89199056a007427a843b019e0d7c5eb85bf1eca0c6c0ea8f13087214e46ff8e0718ba38446dd8dd507e60b142f1425786f60e2a067c07b02fe1e94001807900e6008c45980330fea13b48cc82b509ea16fc12b800307b60ec403c926308a2115c622903d019d095e019801d074e076c1bd893507a208a418f821082ff095c271867702fd095e32a807900f601cc48682568747373434b40018002314a1cec72f1ca20e8a12bc0030762095c03282fd073a0f6c6ec8c531be20ccc4dc8de4873b019427684f505fa008c0d184c505260c7c1bc82630ea648dc0788ddd18ba37e419689b88347007c1cc81a30d2e215400c425785fa000c1918343246e155c2ef406588a601942ef407380e601ec03c84f506c2095a039c073000601e4276839d01de03b41f0846d80060ec45218d710afa37aa0f1c4ed01de191c631865705622094033413b83ca04ec2ae8671199904ee0f2855e80e701ec001802300e604ec459801d076a3c4c0b081e3074e0dec7e789f90a722c4c4c88a4283c704ec8cc81e2827701cc00183b50a7209446bd860f0bea04ea1c5cbd706361d4a09dc16113163452039c0030d1201ec011807311660e2c0f183a7179e000c011807b0d1e1f6c72883b1116600cc21c87a5056a43ec34c91a1027617142e18db4874f00cc00e8bfd17d60b840f080f083c7000c344807900f61a3c3ed8e5107620f6c01188b3006610e43d282b5003a43ec34c903d0c66158c09d850b03c6195c277916f0ab1078e01188b3003a1e94285803306be2f5c1d381e3090a15821d3c4ef0b7e3d9425a438ba33201ce0018689074e01e403d802308da01cc5eb80f10c920b8432b8323064e13bc332407380f201ec23680030d121a3c3ed8e51076201cc8bc82fd0b02195c1c5855788a638446ee8df918ba0ccc4dc438b8b02114432b407388da062c32880730772000c1d88ded045e08cc114925d1abe34d46bd82431f0501ce236800300f21604228845500e50d8e014855c83db008c0f6891b079901ce2368073179e08bc521925d0052159c2ae836280e701e400185810856008c03981ed868641347b0407380f603ac00183b10b82246c6668753079a00a46f28deb00e60c7400c84ad18561f0c3bd838b0b6207b2236c003076201ec03c855721f618cc23683510cae48dc1a1832304c61a5a236c0030d1211b22c2cccd1029160613f85df06861d4a1d3c0030d1e1f6c72887370b0217bc2f383a71471160639f85f5127e492c53345578006498a23ec45107fd117e2f38992855b0ab412189aa835f008c391413b8ace04ea03dc45f00f606542c0800308fa19dc03c85570d1e48842c287db035e394439b83a68b0b13b495584e3244243345b68c6d0ac61564581458188be01ec03c84ef0b7e348c365445f80f2000c22f8580874f4ac42e2913e80f711f433b807b08fa01e400184ef0b3e0e9a0dfc5e70bea0ab484a8a3a80f748842c285ef00f6297c3178a2e835f06fc0d7455788fa000c91083a90aae17bc0df8aea8b3f12d40b985be8aaf155c51e8ef7144505ce02a81728b0b06fc03d8b8488fb11f48cc8581916248822a7c6571df6177a23ec00300f2466422fc4ef074f0ea41d392208753392c3f2875713e626321d3c3a71522189454943a78c5218b4583438b80060e2c574413989de3eec49c813884d3090c7b441bf8c5e189c56641af970a09a4575407980f20ea42a781bf00f2117c23e83a711be06bc33e8fb884d32aa41348b1c8aaf2a0c51d8a2d04d229122a7c1bf00f205dc2f685f900062f7c0a08e31147501ee347807b0fb906fe2a781be875307640bb42cb87520c8a0dfc2cb00f206fa165c2cb0a9f076422fc07902ed0b2e03c8b4b00f2000c2fc85ed147619f434787dd0e5e41bc4d641bf9696492c46f41af800628cc2f78adc80f301e422f82cb0a9e06bc01187a501064a340ee41af837e000c165845f0b02155c13b8851035d16060df88212441155e2ec80bb0ca2195403381ff0961153e0df800306dd0b2e8cc800300f206fc165867d20f61a3c3ed8e510e2216bc42842cb86de2b6c56f89c70c4a090c16585630ace254456c445fa33206fc22f800306de06542a785f52482268a2a7d24113d506be0018adb0bea06ba22fca9f153618a45af41bfa33206fa1d1d1fd21aa28da1cfcbfd064e0d7c1f041bf8b8206fa1cdc4ad117a15c401441bf8be6)))) (q (q (ReplayFast.packedGroup 6 0x122630f86210b46120a236d1e100a60a7a222c1790c3d10ae21585e0888300dc24084a6885b0ab404b89490e5600da008c81b002110ae3368a46882b18ac3484405a2b621f2008c94900210ffe27784b487c703ac17a8752874f2d945a2846516b50e8e1e5875307c10e7e1218954873b18bc4fb439ba06a12b219ccc0b067235ca1c5c1df0a1212042af42bd8b460af417d435d8a2e113c2218c7a869f0d3c5ce840508122e0a1a7c40708122dba1a0c56917650ce62208d74866315a45da42c58ae20b1217dc4790c450b3e26b862085932a2c2ad42c5996e383a161c09f24ed0aae1558449089a31fa15fc64120da312c25142af855e30b2158c2b10b8a171c70142b19b6a170c6df42af9b6a11146dc42ad8c3e188404c8948855738a42278c70850f0a1c6fc428d9c06171c6df428798ba11046ff42739d3229cc44d8bb900aa009c3d280bd01ba043c1f1425b96224a6c7ac425782a205646004239a2be050449e4217a34630b20fbc1d90b6e13bc2df859b1a4647cc14641ed9eaa281a0f1cf55171907560ab8af510de071e1bc82e507a21d4c1ae41c59d0600a20e0c6290f8100ae01583a68367460c488417782ee0a1a0c4c68110e9061607e849482ff1684430411d80661fd2084c12b0a01041e01f841481cf018c16740e58126303a003c21d000d033e7128c028107389447c407b9c4a303203cce2517f901ce7ae8bbc80cf090c122894e80b30c84874404f89fe15bc36940398cf619f457c400180f201cc01c81af0002013c0308058809f000403c8073007206bc27780588073000403980790072013c030c1391f7614cc25a8d070e85013e001800100f600e4039807900460184459928d021216fc00e8251009e0d7c7b2806707b611b2033c31b003a095c076839e809f4a3432b91b51e2606ca01cc65500ce01e427784f500060ec4027866500023a6c039807b05fa10ec162808302120a2c128860f1e2635bc65c8c0b1ad235cc0238038810707041568fac80cf195403d807909de13d402782770cee01cc01182cb05ca019c0418b9b004d019e03c84ef00c3000402cc1c104e5013e32a80010cee01e427a84ef09c601cc03d832b064a16fc2918533038900e61988aa6800301ec00091990b82000c1d880390c92013c1ed80ce809f00e4324863300e601ec8cc804f0006016432880610526019c751807d845e3e3a033c4c505260c7c8a8406184ee1a241d88051050a311434787dd073a1f6a01cc04f007201ec0008003076201e408383db00c1013e039803900f6000400183b100f246642e0811d07b60394001807b000201e40398039023a0f6c1d88d9b087637c40278db1057e31a42d88de4809f000c03d800100f201cc01c811d07b60ec46f58df1097e195c027836106be170417e83430562019c5a38dd3006200d412c85a101ce1c6c076842d0c1a06242ed8de90cd212244e48b930ab63c4c8d2807d1865047601181070c8e19243288e71064602d405782e501e207745e3842b0a422e4c08e41078046195c1af81a300b2318c2ef8bd7085605fa02cc1ed06860ac41f09150807301ec0008003076201e48cc85c100720f6c02c806101cb1924067c6511bd60bf46ec81d50746041c6d88259066207da030cdeb0876008c32b854f1be20d7c1b08f6506363bec21684bf01e2333c6e98db1042e022c07d833700c21b3c246849d09263b14709405980b21924001807b000200e41ed91990762366c6f585c10ca20bf46ec81d50746041c1648db104b2071a02cc00300f6000401c83db00e601e48cc83b11b36195c1b0804f00b204e42998de51e2616c403e80e512b90166001807b000200e41ed83b100f237ac6f884bf0cae0d842e0802303c6039c05f8bd71b62333c10b8339057e096c04580fb0ff5013e1af8df11b36466400f80591ec233846f485df01723b1201cc07b00f2000c011804f00723bec631838b019e246a01cc04f0ca200e2067c651009d00e603d804f06be000403c8003034600e47dd839b055d00e6000807b000601cc027835f03460d841d880790046078c0738bd70bbe1d4c6668ec5063a0b944a88039069e2f1c1d381e104fe2f6481380cf1e2604fc870877b028230a451b89bb134900e621d8039039a14cc22a82510ef6183c6bb8d79181621246b9404f80f6000403980792332000c32b864903aa061402781391f7614cc01487e70aa21482027cfd10cae18cc0018023009e0d3c262803505ca19944e18bfc809f3f4400183b1039a014402b82850a6631140274185800601ec00086570c9207543238073076201e4011832b0646341417281851f7602cc05c83ff01e106163198023030a0d3c5e3837b0b9e09fc3a14185989e000c1d8801d039a014c29990d7009f1a24128860f030a2c7c02741a38ce219ac8d7891a800301e403d80730006008c00082392332195432781a303aa0d0c1558696834748dc56085dc800319540004059803e0bec7b08de51ba636c42d8860d057e29fa000c00300b201ec1ed807923320ec427784f50b8210ec00081a283ef0b0c74b40018cca376417e82cb098a0d0c0288c450001068e001805900f60f6c03c83b11bb213bc27a85c10876366c16481a2838f0cc474b41a39bb20bf4165832b0686313c000c0011b61016603c84ed09ea01cc03d919900b2195432781c70346) (ReplayFast.packedGroup 6 0x1cbc3a08f591d862c423d7c3e707ca08ec1a88c590bb2072443d4375970e159c5e483751cce196c6b24355976620fc2ae855b0f5e313459e835517411ebe46c91ee86ab1ebc1aa483f8392077c59e88931ea920ee17083268883079c220482f8aca1fb48be879f04762b12412c4d118c104fe336866f027d20860479014903715042b848158f8e16e2407c15b178d20368388a8104fa2b2a405c1bf14d626c45008a308ff708dc5f147f592ea3d623f3c5b321f91f8e20284828e771a0c1c4873b1db916ce3c3872f0b661f021d9c145047e31ba18ac357062907fe0ff8b5316ae17bc52741ff83fe19043f141ff8fc641b42518e85076607fc63c83428fc700045ab431584fa0c547e092728767293c5ab85f516a10e3e1c783b28757090c1d5425b8eae1cd43a4825a8faf2a643178b208f2f0a2c14480368daf2ecc6328ba08ceb15a436b45c18b8216dc2cc859722de11722e0d01b1d8910b6247881f07e2429a0c8c19122fd0606031809109821d92004c0230002000c2ce84a320da190421687970bb609ac1fa800904920602004c503213e002401b442d8002190400184a30cea1f5c0ad81530492170421682e7120241ea2e0c001000609242e047d78cd2148217bc19505ed1f1e147901b032a34923e2d0c50cde01da32cc6610cb217fa0b1c40b02c50c6e2ce861f06360a3a273c43d09cd1f0e1e290fe898f1d6462440138dc61d8429484c7002631da06bc0f11f6a08a406b47bda2b2259a366c6690d991e6e6da84c71b791da68548f6b064d1d0e4f88aa106330d5c18c473fa29e496c1e5473d8cda490c5e3472b817a01542df42578b6e095c59b472780a2069460e471b874a12d231cc961136218e453a471585022a1236cc1770d16128c36c906c8e230ba41f4924c85b7159c16d81cb1121181e1b48681039613fc30390a10c661e6c3d087c50e92161c841470b944205245d147099742052450f46e9957205244e246d99d0a471a0c1c0eb030505be0b7889a8da714fc34c46498e121922367c47509591b3633686712225179669085e50d3d1b2e84f81dc8197140c06546b593f62fd40ad85228d633a14259402b86b200aa34fc503059104de23a81368c9b18cc8284551884e06521d4c2ad0c461364007436f89de018219dc551095907c605a81f081db03ac076864c849300040df824901760cec525835f0ca21a7c337908886770cec27785f306dd0cee0df91f3049300042d3824909de0afc0bb42498002008c0df82490676128c3208855184a195c691870b07c20c1219dc5f50bce0ea2124c0010bea179c0df86b10492167425186410cae47ec385833b1eee3af488682108d63000435883a9875228ea358c59d09461904836865723f611d43858be9253a00c446246af9a460c14354c47909591a8e397874107390b8e1719190884f432c33684268d0f0fe40a7855689e313c4778414f83b6053c1074631978e279a2abcc250c3e0bc401b442788f647ec859813b10f1101601a8cfa873b3d643648b10860b18c45fd42db8396455214cc533060a09fa0dfc2db000210140df86410b3a41b407484a323f60b4414c84ef0cae0d44213839d0a762a3c2ab8a8c8a7718b41418e5c873b0e7431689b285330004202859d23f617cc0ff82990a7619f434383670486186a343c6a313d114ee5448ad90c5a3aaa213cff70b5e39a216dc53b084e0d9c12182db244114ee21385f306de000420285e70c0213bc35486870c82128c32b82d106a2365c29d91d28d0f284434389de884f10142f385f306de1abc00084ef0d6211ec21386410cae1a241a891e8884f2b4c2138b008d6317d42f3800120da28ea357c00113a219042ce91fb184e2732355c4750c4103961748c13053e070c04980b917de01e44e980e485470ba40e18e91210a0f3c32882a28d5313bc756469f85d20e8a318c2f100f10dde23d8077136e19b457641ed88f6140c84b90c9046243d20f1c00303c6173c20289f7248a2ba20f1c1ed03c64b420f6c5cf080a078c9208a0683c7000c000862f0c4e10142e781e303da191c34f837683db173c2028039243a07b2130d25d15f107b601c89cf140e277472790950c6221443ed87e5048e1cdc3ab8eef07ca1c5413041e38b9e101401c868f0fb639440f6924b03c51a7e9228a908d373bac60945b382920e142d9911c8cef167460444058bea101232cc2d107751016202925d14b11016315924125a226a21ced2d113950dde1ce89be85f7169c20241c38b460bea0b4c68102d101a61bb80688213017c084417d990205f206ac0d503850a9621f82a487bb025c1ee43c98d021c9a151c0950791041e2268106821b086415140e5821a0392324c2251899191e17491e108da007401090d70c1e19bc45f90c48c1f01dc53e84828c1b11fc014460b89f61aa22fcc0ef0e7917b628190d720820b220f8c01d02b607c22f2c2351899178e17881dc8ba708c407845d198860f322e7cdcf0001170632084a320da0d0c73785de8b7730045b542758ce609d45e3459f81da12122c2c99908ca2622219c933086618822c0cd0710221882060c3990181016602a80588ac3456c454455784861c3a2a8cd0708b109ce86b8272813f2afc04f8b768a9f090c50d4517980216da280c243187d13162b28e64894f406c0004495874a195a1a7c34f0bc9)) (q (ReplayFast.packedGroup 6 0x30b2083c0a50a3214cc1278193212d029600a800f01e6133427b8dbb054214cc22885c11b6a041c20e916f0dba02942f28d2b0a5236f45e78db0820f36ec1508c2d001e143c6d9801501e6133427b84511b6a0fbc0838d9100ae17047fd424f801e15c44c88dbc8327109481a418f8f6a3552050c77d1045005624680151b7606b40508d68814b265422f89968143143c1508c2d1b66113407e80a10082003c03886b90eba21342088db507da3fe2050c041001e10ec22880711b6a1ae43ae884c802b13bc3028c2d001e36cc32a8c45089a255a007cdbb032635a40c58251031e30b4007844d1b65003e00781f3032635a400a8db9014a028412786b10f91093e0c781931ad2062c2ef82b114a631144848db081430294662818f185a00ec07a80151b72064c6b4865309a636b479982cd091a408a007c0151b72064c6b480f308a2008c27680a1001e36c2126c301061636a43e38d90814336cc6da843b03e60294662818f185a00ec07a81931ad236fc3b687630ed61b1436080a1059a0bf46d6902f1b61063e00a8db9031637146dd413382c20574099851a814b064c6b480a50416342c1268c2d031e34ac6dd80150e4a36e2126c0151b72062c8dc820588ae36ea052c1931ad2062c079824f1e3e30b40c98d690316089c695818f2076342a00ac1931ad2062c1288015032635a40c580f30416342c0528c2d031e352469540a59e3e0052023cbd90cad005600a8db2808b3484695401b81f61c640514015831603cc00a843b0896021c6164015998a064c6b4818b002a006c06f8c148037064c6b483fb093a03ec00d82fd0e3240fa00dc1931ad20fec24e80fb003607cc38c8ffe8037062c0c9824d1ad1005600a8c2d1b5a331400d849d0d8e1dc43c087cb014a217c17e83011b2236fc6d482650ee60d1c17a8db70c0212e200dcdad185a1aec1664015998a12740238449003600740288d910b620fac15b8dad1a0a029402286c7002a081215bc2b71b6a11546dd43eb83160faa15bc49d008e064c6b4841907de0adc2098dbb05621d6c59987611b7a15b429485bb852234aa224c18b08910fee25f84bd1b7e2ccc6de4193831603cc0c98c2d07f634ac0c68f711a1511260798f1287f7064c616818b01e60fec6dd442f81e60fee80e8f7f1b7a0fac22b83c087d703cc043419380da08ec31f83eb00da08ec0c943eb846636c21e0c57d1b710d062be8dbc8623073c0948d2a8237111c6aa41119f7a35a2079ca69023636e406e80d901b636f425e857d1ad204445e68117185a33146d683410622046c6dc80f31f1a0b321a0c0d901b6037408d8db91b7a15f46b48bcd068233121bac56508d10d0624e8db2859b0b3440e4311823636e42248db2861b086410d8d55237e34aa183c1a51a55046e08d82c38c9e36fa134c86b1b61046e13481191ad208740878cc5022a30b4265811b1b5a36cc02e91b10d76414a0c9c18b0c7e064c78e8d0a84d329a46de4257943a084a101c1df05d20dd20a2cf590e5a3d141b48b470bb20b441a883c10622072411d8c5881830a2414585ba805b030450f802d0dad01863129240805b080c0a2802d09de406c030402d805a24ec3d2873d0a360ff429e4203978a0c1c59e802d028a030450f893b0486080c3128bc906ee2efc1f3874d1ca2210a101c0c12482287a0a2c0c1143e2e1c0a28bc50c5649020a2c0c1170e287c49d85bf04ee09a4348873504060e145b1814504ae267a101c4e5040509a65c386271091080e0608a1f04860d04768402d959e030450f802d0e1209a4100c20104061bf438090bf1d661d541c2830d07d509a60608243143d00b65428acf0182287c1348acf04fa0d5c0608a1f0e9e1d3438e872f05860e145c38141216e2f145d98273005a26f45df4375885e47ba060c37507f62b3c06082d10f8e373c5e2853b06ae2a12060c3fb159e03045df856706ea406c5e2862d05061c543f586910c663b0439a862106fe118c55847158c5a0a0c3488e2715690fee0608bbf0ace0dd41838b3d1276406c1748bc5150a0a048d68b0b16461c54321817917ae0fea38ac307167a0dd40608bbf0ace406c5e28a85050246b45858373218a076c49d82e9107a1c5459180c3169e29946918697170e0d443158e6886ab360440b862081830dd41838b3d03be0304567842f06a903061ba8307167a109c5c381df05fa18bc348873510c22f146e7827722120302430c375060e2cf42138b870c5e0a0c430486f968e46447e886510caa348c5a7471583b205da1bac307167a06545e4893b10de2e1c313837517421fac7608715178a22cc08e911f177d1c565e4886f170e0dd45d087150fed0dd65e4886f170e24ec3918bc506521ff4439922305a224ec1838b3d0e462f141ba8bbf03be25441e8856306e6204a439c307167a118c2328d43177d21be1838b3d032a02ec1ff81f702ed21867d6869104761cd488491ce909f3eb4734869104760d4439a90e312521762421cbb30ade1b4a366c3b70d9920fe348874922ca09dc73489f520010c1e1838f530e6a20fa183c30720021d2441f430784ee0c1c1a882d105fe0c8c567430787ca1d5c183439d84760e72183c3e50f621d3c13b874120020b443488307159e210c5c3862b0c4e2f14424d01b1791210e5a38a1f04b620fe40183410da51ebe05d87af0e9e) (q (ReplayFast.packedGroup 6 0x371200ccdb31b76001c685800f023634ac090813d1b7a006407d8db50f3631dc29486ed0ed610fc80640fb90c636ea00ccdbb023634ac09e8dbd0446001c685812100be022c6d9804b001e03cc6dc810701f607cc0c784bd1b6a13547428019087611541968f010251063e21e84bb02bf31dc29481358dda1dac806411b826a0a4205ec01d06f6431405e4111800e342c113822d023635a2086c77d00e1041e6dd81071b7203ec0038d0b0086026c0868db508aa3a146db849301461b0c3ac8110825b0d046b4411188aa3a146db8db9001e36cc2578c490a8215c46de857d0aca35a40db8982821b36e40038d0b008612ec6d9849d087a006a083cdb9001e30b48128db2819b001c6858d5503f230b40078db3204a36e46dd88631b6a46341f788230d6e1d8406682c281eb03d40d08dba81eb089c0798254808b001c68581fb0086003c6958121008a1b7c0a6850f1b76115c29a4045800e342c363804481a7001c6858d670dca1b14022cc11092e36ca011c48d08c612ac07a8db3198a1b1c362808b01ee1b9c0228d551262008a022c0071a16138c0078123021a282c3da8d2b034a3712011c0230462155473640239b6a018c0038d0b001e03cc6de879b043a01143688c17065a34ac1168c18801b1334079800d020e30b2006c00d1b6a044435b876101e636cc3b68dbf01a6008c60c411181fa001c685803d00da003c8c68070801b36d40888c2d01fa001c685803d1aaa07d426684e308c6003c07984f7087601c42238db30d6e1aec50587610dc600343da900d1a5608d43cd4111899a03cc083c45709ed03d60038d0b091a12ac6088cc4801b03cc60c800d1b5a0cfc6d8400d800e342c09182190de6073c2a080f31832034c6df8db1068a36ec0068db507ea114474e91050b3a40c2006c219011a018c264800c81a70d346d840458a520114050c529060e36ea043c455036e021a03fc4db23e9008e1178db08017208c07a9022800f001c0118cc5001607cc6d981070876003c0208db507de36ec1508c2d10461fa435b82fd0ec243bc6df8653049a36b2020c4511b75008e0058007004636cc08389170416082417e8d690caa355410c864f1b5a02346df8103066626e415281928017008c00380f3001612ac192400b800e002c61682a11b75002e0838cc5000e36cc005807f0082041c0368007004613bc2e08fd080ff041c21d800f10461adc019876100da001c01184cd1b6631143bd84ef0b82194c2428dbf06361db46838db4801701b4005807f1a7a1dea03fc0071b66041c0058d3d008310ec6628d910b6213bc0f180d2804736cc083843b001603cc6db8023025a01fc6168dbb033601040af805300ae028466240419b6603cc011807f185a01046db81070876003c0f98111198a208c07a8497204504460118dbb025a066c7bf8dbd1b6e001c08384511b6a1304079807f185a36cc007820b041235a46aa855d01fa150c827895b0562194c62240239a5636dc0118dba814336443bd85b11ead008e6d98007020e10ec00782a108a230b46da84c102220284402891f198a1d9c622877b1d1a008c79f4111800e041c2288db509820a846168db30a5236f42688111030b36d400780fd209e09a41584129985a003c03a8823188a1dec79f8cc4804708240c740079b7636e4007824f035a06c40cd8d69185a34ac0948db51b6645fc35b87590afa36f401180071aa9008e26d8c2f0462219c6db4007801e45fc35b80231b6a086c02e810501e602340c280070f5a36f425f8dbf179636c20c2c0f3065a36c42be8dbd09b63182094c24f033634ac0d68d691b7206c461681850a5236f425d8105020e10ec00780f31b6601048bf83ef209e1adc35c86c10dc61e0c41c8cc5025235541048c2f095a0c92094c1850a4e14ac02e808d02523c3c35083710b261f4439c8388849f002c29c4081836202020c8c36705f245aa083c00b0ea1029626e86568017002c6dd4015930a26242f38986801700546dc850f01e614646d981070a660294246800b1ee230b2005c00b001e0404020917f0d721b043ae8783109a104420b8db507da0fc46db80991a0e3e442d88dbf1b2240cc2ea87b6820f06442468106832300546dc8db30016143c007824f03620642127c0151b7236cc005850f001e03cc0408191985a01048bf86b90eba21342088db507e23a146db400b81e610f42258db5001630b2052c0a51b6600546dc800f0a66260c9508996814b36cc00a8db90a1e003c083843b032236d41f7824f056e30b402080a522fd0ade29980f31ee1093e6d981911b6a14cc079849d091e126c662833d00a60c946b481f3041235541278f131859093e10c800f22fe1adc377857d1b7a3e0469585271cca3caa0c8c533087636cc28c850f001e03cc22a8c2d020201048bf80230d6e1ae436086ef0eba1e0c0c8849d091e33146db833d00a60c9473783f51d8a341c6b481f30412054c2a086771aaa31348108219062106460078989082e3e4400085e71b7e19044c341079b6600546dc850f001e03cc0838db500163a146168db7089601048bf848f07e20292083cdb3002a36e428780f3087a0fbc29e8157033606b40d883251a5635a46168cc50082064424e80a5a3b61ae200ac0f3002a02940838ff31b5e36f484b8dbb054246343dc4107820e36ea0c9cdb508a6) (ReplayFast.packedGroup 6 0x2545e5800b005d01160038d0b0242002c6db83f30982003c07987630ece1dbc746846b02ea31dc3da83871b7a35546d88095179600be7a8918a804734ac6da800b1b6e001c685800f185a00f4011918d005e2012011cc2d002634ac6da800d1ad214a46de822b004640d41574023800e342c01e800b1b6e36d4260800f004636e40808f8d00e101068bf8101008d008e00682971ad1004e0038d0b1a5604840058db71b6a13040068d69001e004c6dc8db3092e3314011918d02be0a5c6de402f8ece1dac74686c10bae305a011c00d1ad201347408dba8027002c6db848f1b65003600683c1001a08740058db7000e342c0078db30096004c6dd80230876115c2288c2d1b6a03f403886bb0301008e011850f0ea1008e0038d0b1b66012c006800b1b6e003c0118d55024607d42a1802f0299008e6d9800b1b6e001c685800f008208b483f8d2b0242008c6628045000e342c090805f091a004c0058db71b660fc400684c3043a02440078f290da21dbc1ba404581fa085a020c095001a002c00380450082435c290866d0c9e18740008cb6808b36cc616844d00b101066dd8db3001636dc007804109d6468c6628497008a06944c04041801603cc27b91a3096500be48287f8802703cc02e8013185a08140178cf31b6900be0068529014201d46dd4013818e001c6858db30096002c6db800d0986003c017843b00e21adc02080131b6900be6d9844d00da36ec19680071b66003411d80f300fe36d42678ff9005e03c404981bd113614da03fc00f000e342c02580c700e21adc0058db709861064009d04f002634ac03f8dad0ca60ac2049c00b1b6e08b4466811080bb031c0038d0b1b66012c0058db7001e01746958093185a03140648db5231a0432064c32d01e6133c7fc802f204e36c2062c0071a1636cc025800b1b6e0034261800f087601c435b8761201a01046da409380ba34ac03f8dad012636a419b86531b7d024e02e8d2b00fe36b41968db3001636dc0038d0b012e194c6df8db104661f646da8dbb18b6331424b8c1120c21db203fc0f3065e0ccc6d88da91b7e025c7e4405d801636dc6d980071a1600346b3805d185a034c66291a3000e342c090800b1b6e130c007843b08a6057c6da405d9d1a1af40638db3001e1c3202cc00b1b6e003426180071a16003c079805d007a03f403886b70ec21d64064832d01e2134c2678dbf1b6a0fcc4028e170aca18dc2374023892e21c2006cdbb004636f40068db5087e36ca011cdbd0046016407b80fd042e331202cc07f001636dc0068db509820fcc0118db300b21ae40038d0b0096018c048800f01e601c4616830d0da20cb40628093104a36c2062c0f300fe13440058023180d01fe0058db7001a36d426083f3004636cc02c877f1b72041440f40598ede002c6db80f300b236e426884f7091a206c23440598ede206c6244023801636dc0068db5098236cc0118457030a30b2011c00d1b66002c6db8db9091e041421d8db50046355411884e70f021dfc79c876f0846312415885411e95008e0058db71b7204140038d0b004607d410c8123091e012c1f9806301221e043bf8f390ebe1a9437888050846104c1b5858f039e13fc34285ad1cc1008e0058db7091e139a006c00b1b6e001c0078db3001a36e4082802308761154616917f008f1b043c1881e8047136c21883f7000e00662908534801b136c22884310f9a14d2005c0071a1636ec00c8d69008e33140fd810710c6011c66280191ad2001c68581fb020e36cc0258dbb001e00342468023185a46340054047808e12ac6dc80191ad20d0402c8db5003235a46dd80071a163a1403f843b08aa3554616881b088d01fe118807e80b300646b48047095636e42468db3019a355404682190236031402c809901e60cb407882371b61046e21e84bb00c62ada066c059018a08c48fa40c5808e12ac6dc80190259016602384ab1b7200646b484d70681011e06280471b7200646b48dbb000e342c02c80cd1b6a39bc74291a90a8211546aa8447185903360668c2d189e031400c8007185e083a066c0471b7212ec6d983ef00c603142b180191ad204140038d0b0096118c007917f209e1adc3b086ef0ada1a146178d55011a048c10c81f5039e3f1434e8e3d09fe0da42c98eb8818b00646b48047068236e203ac42f1a5501666d9843b087a3a146da4047803235a46dd8863001900660038d0b1b66012c6dd800f0032331402384cd09561f247998db50876115c0318c2d019a0cb43278dbf246e0ac43b684c90eee413c0628c2d001e3ce43b587650d8203fc03a8dad00b21dea066cdbb008e133400c8cc509563ccc21d87c91b6a36cc04c80071a16003c079816b10823ed46de879b1aaa34ac2948123026a31da023c09901e636e40668db509aa011c07882291b61011e04c8db9019a36d426a8db1069a011a066c00f1b660334616917f0d821e0c35d810100ba00646628dbb023e34ac148811b044e00746aa808d025208846de84d71f7904a625d8db3013203cc3b2832d01e213646df8821066636a42738dad091a44ca08fc4bb1b76047c0078db3019a30b48bf86b70dc61aec080805d01e631dc6de8c2f02d63554196808d043e1d9208fc0071a16047c09085ba819b00646628dbb036e3f2a00cc0071b76342c00c8d5503f2041c06680fb836e))))) (q (q (q (ReplayFast.packedGroup 6 0xec40168c2914c2017c57741a1806a16940d0419b812e066a0d0c2e70335067613882928337187c46386228327228c67c418f848a0e7a0c3c26704ca22fc7514185848a090c4a3418186ce46b48e982bb0e7505d63488fd302bf1cd48ea407983b6070c4a4807900fa187a099c27311fe015c099415d92e249744b9413d80ee14f2099c1330a4504c609e897d12fe04c40ae85ef057e25ea0aec00312fd04f64bf8601000104c64b0813d026225749148958827b04c44ae8961026b000c1244131894e2582096c78d0f161e1c38187ed0f4e127a094c2451d9101c68f6807080ff01fc210403f858e00fa08fc4d70c19046e2f08444822304c469e410d8b42275a083ca7307f9041611787c2800b192c0024101812e178a07dc68109f63d547a18b670ffa16ac75a407380e634c207cc0f90002295207cca5501f209dc2e780f3144e29540018a5501f209dc2e785fb01d205da07cca550006214451940f7965e27c207acfd103d503ce5b080dba4ba07fa06ac63517b5034e2c887e0819f0d6476540598f0e1e6402c40cd8c4e4572065c35f107501c60388dce81931904532409f813e2832063cb3112e605b456a40c58186195a043c28114f501de043853300ee0284054c9552026265a00fc6011332007c27f84c480ef021c2998077133a466480d89a10c4e0dbc4c440778a66021c0508955132e18ac312898913423eec03b846324922662050c533010e20b4391899d014218ac316898913fe259a050c533010e20b4391899d132e028405489731eaa1ff43d78329131102a62998087105a1c8c4ce80a9015b0a044b040a9932e15a48d6896f0152032c4cc40a9905e1f3c28c8834814314cc043882d0e4626744cb89670142266458a8519105d02862998087105a1c8c3de8503106a1ffc04ecf55132d024e2c58fd2810f129c0018533010e1a2434787db1ca2024c2f380091eaa2652049cf551325021e25380030a6606fc4a789930e2625b203fc00b038901de8cd850321ae01b4864407586863bf4191404384b61a4200fc585134100761b985d0802718bc3e7400b8026010c049800b003e0dcc5cf801d0086024c00f801300160dcc1f18be7015a154425684b309de0e94395883d188201d41cd808680eb1fcc0bb404388f601d409d839a80170284009855117ce0004049801f015a002c25684b30caa1c1c395805512061f043a78043013a202c0544043a20601da005c0930042007c00080130aa200a42b18785173e19bc00589030f821ff40218edd00fd02b606d80d9015a1c6a005d199001616f2054c54f07cd0286281851b21ae0284029815907fe14f2050cbe70a060674049c0130aa200940148be708f611cc23b8785179e2fbc1e6407597ce11ec03a857702760bc432780d502f1021e86091728017000474d8043076200b403f829b001501fe0008b0d152a27541ab824303821d12021c001150e28c4314804280ef00041d8880d1b3501d623d842b0bfa0a9c310844103ca19140bc83a515c500762aa80288027004c5f3807500ee01fc05d80b9003a393428e407fa15a01da00ec55f0ce2443c285401388e601dc2aa847b01320074328835f17ae08dc66691c1079e068c1d883430002341c00780130059007600e847700ee155404c807f1d461e5c01b80b90d2e12d417084ef09e60e943278825199a47040d1817680ff0cac19180b905ca00da00ec07708ee11cc018801d179e033a03bd18306ee00a403b8655095901de25685590a12460c8d08075017200dc8f8855d00f63b6c1918263051213bc275864f211605da03ac13b09624abc41d83a480e3165c03b828905164014240803680db014c097820902b9017e14d800e80bb12441e4405989fa08e2026c0bb04ae2d1a01fc0ff21e200fc38b404b816a0c9a022cce3030e410c2ad4043911a26c2020d241136100be00083b1004740f4016401989ba134c22c400d801a004e2e2828c801f36ec00c843b001a30b4009800b1b6e003c2288db9008236ca00cc013004610c41fb8007003236ea011cdb3001a30b4009800b1b6e003c26784db1b7236f4225917f03fe1adc2b284c6801b36ec009800d1ad203cc0434013801a35a407a8db5001a35a40798d2b0046004c2948dbd1b7606dc2ba81f31f9600346b48cc501f6041a009c0230026001c6858d2b0242002c6db8db507e61304031800d1ad202440228805005e1b943b786c510b211ac2a08601009636f42a18d55009a07cc1038cc50086028c07c80a90d4236b417e825905a62e3c6d4404d801a35a4112843b03d6007487c8dba809734ac009802f0dca1b14025804d03e6017402c8d5480bb07cc0068d69000e342c04a8207166633146d6804301f2028a02cc00d1ad208ac0078f8307723f546d8404b9b6a002c6db83f3098234ac0098045085200bc372876f08d6164442c88050876008c0038d0b0242018c04880f31b7e172c30186d51b220124350825f009615146aa404d801a35a411580f304a5012e031800b1b6e02440038d0b02420fcc02486a1001a35a411580f304a6001c68580490d8a00346b481f3040e331413c80a8808f0f1c92c402f801636dc6da8d2b00260114402843b07e6130401180071a1604840318091001e03cc0ba8c770f6a0e1c6de8d551b621b546c88049005e11ac3b886a504ba3d446d4402f81e6) (ReplayFast.packedGroup 6 0x2c4c4899d0c5604f44b3819312aa1f043e787a70f12058c4c78503106a0a0431c41938016080c00f413d933a02740ae800b13120a0c09e837f070a0d940a08aab0506228c2b58012827b002c4c4862b1d0d02764b0836910a6259c09e89890f5e255412d8803013904f609e86270c56268480d899c82c30584128818f032505560c78ec9132d04f61b48853107e259a09ac2e907d21732048c18f07cd016602c91f30f4e426a047c0770a45007e4c4899d1342007c047898e803f26744d086251342265c09e8939003d023e05687f6811b32dc6e5802c81171ee42b88e3900020e9a044c1550006055404487dd011502260aa800301120554045c2210d1d0226044874123760554397808b21aa000c44c408b8e8246ec044815504ee173c10c828110b9022609a87990e5e1c74046809103d607d40448277070a0dfc0a0866321ae022c118854d11ad022e0468091041d02260fa81eb02aa04d43ef87990e5e1c74045808f0b9e078c51a8089040a1fc441488848113089c04481c483eb04d439781f504ee0e140a0837f0cc607ac38e808b011e435c10b888924ea21b210bc799011a02442a641f5826a089c0f5872f03ea373c51a822b08f61e6438e808d0122022c047821684571cbc51a87990e3a0234048808b011e12cc02990d7042f08143f8820f8a9a22220fac1f506ce089c6e7820f02aa092444f420f800605520fac155026a1f6c728872f044e02241c081411d3207d433685070aae18cc001815504924ac444f41f5826a1cbc4d341eb8fca1d5c397822703d61a6c113808906ee406c1748277070a0dfc0a08365218a1d4c1f3823b21c603d20f5c2270e5e04d40aa87db1ca202240f5820303c609dc142837f06ca43140f38b4f0c6619e20f5c7e50eae089c0fa82270e5e055480d87df0f320dfc3318205105223540f588d6840b0234048854d122504d63a08227011208ac10b813511a646ec4538377026a08ac10b87e50eae239c3cc872f011a0244107827719fa0dfa09ac22b042e1e640aa808d012241ac11c8233040a04d44894205844e02241bb847b1b4a0812119c091011a1e6483587410df6089c04588d7237642444528203106d083e113869b041d085e119824d04ee095c1278091011a1e6483582770e821c74045808f06260d5c432886d2376002c10b42578e3a022c047888706260d5c43442338e3a022c1198257110e463c434425784661c74045808f0fe2093e4428091011a1e6483588890e821bec113808b237642444418427106109366e7822684671e643a0808d0122023c47688db20d6244c00583bf115908ae3f2875702aa08ac119824d049e173c32f888a849f0244046879920d61d04397871d0df6022c13b8231111246ec848838511060e4c418424d84660244046879920d61d0437d82270116424411c89130432080c4234239a036089a119c227203623b2118c08b011e1262115c62b1ebd089e00081548443055433e867b113908163a086fb011a022c8dd8204843346ec456420f8f321d040468091043246ec10742198e8246ec453421791061e64397871d011a0244045808f04ee0c5c1bf86290c5e198c45a88a50a9a232423d88aa841f41ac4554205a12220ca0d9c3b7067105560aa8857011a41dc37c8ec1040a06cc490420582aa215c83b86f91e8a46ec45c870300162384102892f041e25043138690841f238437c8f45237622e437f871f0116023c0388597112a18bc94a8316840b055442b90770df23d148dd88b900162384380862b0fd905560aa8921040a1e843a4820f237622e2107c219128205544908217112a08143cf87ed041e2284045808f06e6159c80d82e91d9624bc1aa862b199602ec470421982aa2484102879f0fda1894313892f03ee2382102c08d03673db44874155842e225410c88b9040a451410c88b9042e22541028c571db2050441581550366158c2524219842e086444a4217842e248404680910116023c43f90bd06ae09f43ce4217811a023c10b88b9217209f443f421785fa1544470862f155e21fa107c20f112a02240468091011e085c4a09223125e07dc470862723ee248410fc11d1165085e10c88b90406085c4904219811a023c3d790b911c209dc84386270c5608644a0420f841e22e4475887e841f0bf40ca8089011a0244045808f043e109c490820f0e661cb438f8ec10fe241ac497872311f5087e470862f0f9e3acc10742199b9e24ba10bc08d012242f476b908c841f1ecc43f420580162384313862b128201c449741f9848a223a004c1bf0002092400a81f9040a2ebc0fc8015037e17cc00485e71539081646181f11de507ee17489b70f8a01f431041f18cda141c28185050342183c0f8803683d741d40f58e3e802b092400081bf175e07e400a81fb040a2b94546862b167625ac1228779066a41ca102c1fb037e00040fc8015040a06fc1248b3b16aa2b9c4b482450e1d07ee0fd81bf03f2092492e8b3b141e260a102c8c3038907ee315867d20f5005691485e703f209240df85a7167607ec0048b1d15d6144c00a41fb80122dca0fcc2490bea48a452c8e4f0fba1e1c12485f50f8216b47528a5683eb09dc34d41eb8392118c3e241cf90aa0e920e2c5030716021484f8bee826f03bc09b41c1848627f20d8c9f10dd62b820d6c24512dd06961ed8d708347)) (q (ReplayFast.packedGroup 6 0x14940b040ed815e02d4765837306b2431453e81db1291038e16f80db820e14f2027c0db009d02a617480a881bf13f42b3872881bb0d7c17140d582ae05f2038c3cd07961abc0eb81ce809f0354027837300e22d6c06e89f101be038c079856701da01845b240ed81d22aec09a40e3809e03541b9807116b60064074853f0ace04d206fcaa101ba27c4121807116b603e413e8f690e861d3c3aa8b450e5e1e643d58a031cf2198c2718515232503760388b5b01ba2a840ec80f30c5a0a0c8c4865d1ac9037602780dd01d2406c0bb40dd80e22d6c0278b65003203cc31285670fda1e7c06e884f074d03760388b5b1c7a07fa06acae100e22d6c07c85670301003e80d800e809f2c5c0388b5b009e27c4045c1cb0755013e0ec80f3009e03545a2404f81162a8403880f3009e038c4f8404f962e2d6c0ff804f0c0e30e2045cb1711d603e2038c0711542150446780dd03e6037c079862d050603b41dc800b03be06541c58083011603bc28186ca81df1f3c3c486910e6a03cc4658b4d069e3f4c91e8d530b1e1634091814b03a21bd400b40ed80e22a8406f80f305062c5c7a9872f0e9e2bec07c40df83b203760388aa101f209f44f8835706321ec45a2800b162d01c606f8b4500e203740ec80f301ab18ac06a40dd80e22c5c1b489f101ba03b46e7824311f903b603880df168a27c458b80f304b6105206ec07101be2d144f88b1716ca189c02140d5962e03548b2407180e22d9407681df06c6158c06f8b450c4e1f043fe8edd15c20dcc06e40ed96ca006407980df168a189c4f887cf0f12058c5a689510ac603741b981b080e3037c03880f301d200b42f580f881c71ebc58b40df80162c5c0ff87af01ed037606e8085041d03760ff867109f2158c2b885030aa62d3406e90c50032002c0798ce91689037658b80f706d2076407d80f281ab0a0407c40c1844614a40aa408d9d62397c66d408b87320a52041c3790a1901ee342860a80bf18cc43b40238046000c00740238032017c0119199005a01ec1b480d524fa1cc202fc0192332017c040d16500f709dc2df405f9662481c0bd4023967e189c590400f8f4a003c8cc82b4801f00641d8800123320f6c011868d06fa003c01683db004620442e28df0805f00048cc802f01be017c80480331165017e01780ed005a1e9407582b3046e08d466e82b107620eb433385b6805f337400c87a51dce15c46118579206a03bc26d84df1592081415985b70cda199c1649049075a00ba00ec18f0349006600c85710016007407180190ae2002c866801d023e157c0f3805f0cde199c06085be80bf079c2dc928d0f2d007686686170a3900662db80290cda19bc333859515ea00641e683cb05c2020402f88b303ce0784137801d018600042df831f0e36068a02fc0810cde00641e582e10b2a1664333866d04de00043d288af005a10d4041807b075a32dc1d8805f1eb606c2040c66f00320f3457a81f4803302344e980dd0cde2bd433680290ab2022c26984dd003207640018cb7041e0d743d185350102148200cc9d30b7e137426980dd01de16542cc86672276117400c8fe303761c9a045c66d0052156404689d30b2a022c267865706a2000c65b83e50e9a3944369408b8cda15644e980dd0f4a138432a84ed09d6076416580470b7e19bc57a86d5011502363378af50b2a199c33680290f4a0e547448559038a2f5c32b808d07aa0d6424a80c3021e04541958327008e022e0de8a41011507161ca83d7011b0004353808c837b0dcc14485350a7a1cf40e281d50379087e33f8cc917b5035633f80d48433002c03f802908e233342b9421786c246f2107c9f1165e07fa102c1f7043d06169588edd09960d9c3ab87350d660f941f390d51d4e040c10e818483eb076c459405f8762017a0f5c8dd160907162828fc6837b23cc3cb41b38302239429284a0811302244134109811204220c9c0891e2106160448bd282c3022461b40178112005a0aec0890ec905560448f4882672c7c0de801e8263063c0c28baf00cd017e02f802c824b274c5e7404d809a3b7c3094013829a04948c3801280bf2bf402f8a74815b171c700409d89a2174a048c2e90882431200fc0911342064c04e899d0c4a055400f86910eae1cd4610896f0f5e05741b980ad03e90276048809d131207dc0c7816103ee0944099827302de466403b919f026224b40d9409d813a266404889a10c4e11943f6879f1c7e265a0c9c0911342259c0c98195038a05720c9c0911342259c31486910eae064a048c1eb012205720f5c1eb1312406c4ce862b015a45920f5d01b0122057404e899903d625540e59205132d07ae048815d133a1ebc4b387bd03c718b48b24091813a2664048901b133a078c17489670f7a18b40f5837303eb02744cc92391f2e1a443f681410e6a1e7c68b8e4483d725bc3418d6483c72674251802d0bd62582054c1f710dd0246054898f013a26640488967203626743de862d0d223e5c39a814121ba023c36c896e812303a4016809123a223ba054c955029202744cc915f0f1a1d5c39a838504ee1a6c054896682c30edc0b041c5862a258209ec141009902a613e8960813b02740ae800b131204f405489670c5e1a443ab92930327063c7b48960815302740ae800b027a20b4038821f0016262403889a10c4e02a209ec09d02ba) (q (ReplayFast.packedGroup 6 0x1a0434c88030eae0f9c1f2823b0206019c76c801e804b0094022cbb10a9e3b22012cbb1008a3d542b48b090ffa0d9c1ec872f0e8208ec8b58141239e2ce401283bc807f0dcc10190c501da004c0e48a4b007e3baa022cbb11eaa200c3ab80451db22672022cbb11eaa200c3ab87fd0e820f9c11d804516720094588404597623d54401875707ce091c11d80450026019e5d884ff1eaa1ff43cc8569240a38f40e48ecd17623d5440087ab0ffa1e1c2b48b9d06961e540a58511085a15fa022cbb1008a0f5c7aa88030eae077c62b869f02820d2a022c37324120f340fe8012807f1d3c3a687991ca248cc2a440398ace35943f5865b1da500ae27e83ae804b2ce439786c91eb100765f2845b009d00567a98f5904ee04f2000c001094e00ac00080150072019c00e80c50026009434780450fb90006062801f0056019c000801d00263eec231803f228201a416e406780ce29cc3914067803a00040158b3b0ae200941ed8066804b009465b4067876a37ba012c015090d000600e8001004a13c4539802b0a42226c336850700ce009c03680bb032a0c14041807d0aad01b6539821517720c1417883a880cf13c459d80b72402084c0eb8254804b0004539801d02a6056c01286b5101e00dc1ff80bb032a11e4354894908f900960ad8a73005600d40128bb905e2014e03c8082804b02ec10480830329000600e8571002600ac5398001196e014c0338533166e056414c851b038e13e401284630a8e1e7c3f6805b1205019e1da818f04a235f2029c02b001e043a000c02b002a29cc00e80131f76118c000805b20360a64083806722822be2022c79916da138c25684630a8e38f43318a0716b2264a00ec1ed1e4a00ac022800b00a60072034c23f0a262752029c6490bd901164ff89390aa201dc86b81ed00563c9402283ff00da082c34f8001076a0f6c0d280eb1a6206b417b80c702da374c5da82d5157d007600083b5003900ae277802a807f28341d98b30805712d40628fcb0a3e00ac01f84b5017212b453991f3018a05bc029859d01920e42029cfcb00a500ae01f84b5016602e453984ad23e6031486b8503117a11cc3f7803700560edc0a28068807f00fc45e90d707fe3eec2398f21018a3f2c49c80771d5a140c0368c1f1f021a7c08f83b7014d014e74e845c807f031401f8fcb07fd00fe01f845d1d3a3eea01fc4ad08f2031425a8fcb14e600fc28d852100a6055201fc0c5096a3f2c09c80c5096a29cc01f8055004e098c366403f896a19b4046861f14e612b423c815d08ea18042de808f018a10ec30084b51f9602341288131076e194401f408f8cda023c33480c5096a3f2c539843b09e2348c013901704ea0edc15480d7048a00fe6b68d63181600fc6b7408d82a214842838669095a29cc23a80c502be009c3e98161011a0edc068408d85e6060c046416186b23ac20afc26b0d9905462568a73096a11e40628fcb00a6054428d81558cee055422e4151896a03147e581398a321182062c53316762cdc0a8851b02b219a433686710272178431884ef096a12b40af82ed0c320b9c77f8ee30189057e09c84ef0a66128c19d41398a6604e20aec671155a2fc20aac451091505162818ee7023e313484981e8826b1c1476582e9019e2f2c1674009894e0022084c3e505fe0eea004c00904c20d9c85590951c623aec3ed87e5031a394439b8e3110a201241b3867d071a1d5c84a898d14863aec0c283e51d4e132c199821d0b920a74081815d02121a4a08fcbcf045e156a08ac0ed149502c61088a1d064d021e17483cb0746274c1a6848880e303b414f4013810e004c000901b00e1028613b89f4810f004c0048003002501c692e8ba4802f45c4054837304323692009c0b11776021c0388b7d01622eec00984070c563f4c0af8414802701c45be80b1177618ac8b28b3500262f040588bbb009e01c45be862b022a3e5c3fb8141172e148c0508cb716d1004e009807116fa02c45dd862b05d206844788696802701c45be80b1177618ac48e811503e62b1c14191891f2e19841b5836d1fa61004205840d002e1b8465b8b69002502c608f80b10257406c00c40b180e22df40958627016104ae59a883f023f0454949807105822cd408f802d0af6489a08fcac71dee02c680d8bc080e301c459a811501621ebc56340b180e22cd44758a7a80e3248c08a81f7177604ac0548ac70c5a0a0c0f58071172e1fb48c4878b0cc62b0c027811f09e2049a038c115124607dc5dd812b01522b1c316828303d60dcc03883d707aa0e943548d2303ba04042d284a3023600b405885e907fe013a095c115124604ac0ca8919032a02ec065802123e6195427583a52322075c1ee8c5904262fe477992bc825727fc0ca412786e60d641e583cd05de075c078411f89d21b3a026c04d028903e6204804e81df03bc07c4115823e129c08a411f942a090c7648baa822b000c08381bf15fd043e2df84ef0b6e46642cb81730969016e2d2803105e20de4041805b117d041e1c39245037e1efa042c503010901662b38058809b050402640f78ace03da07cc7c10d221ff40c240f789fa2d9a079c2810cfe128414d836701e623947fb81b30322186c31e863b031a04ac0b040f38b5e41e2077c6910e6a1f043fe87390cfe16245f092b122d6434476e8fad1cd2049c31e863b031a) (ReplayFast.packedGroup 6 0x36114800d12ca08a4006835f06c2006c38280f1182a08ec8d9812b003a000c00b86251f5900761b9870505d205e42518a65218a29f403886210e7e076c333894900a2133426a81990039006e404800d84520034032800d0452012c8b6800d0036000c11486bf21520f6c8c8832304ee1a5c0bf8a65005a075c0b9400d801a0edc006803b064e0f1c01981ab042500ee01d83d5001a00cc8b68229015e2f3412a81b50372030423082ab009d030606184cf1482013a01dc3b1001900ce1148253023200ea00dc12b001a08a4025811904aa094c0d5819f03ee45b435f83df07b617e43b488b30692465c1cb82070066047409f802f0bba10e40e78dcb00590036114800d0036012a032cc3107bd012e7ea865680370034114801b04a600ee085832714960b4400b80190006162c312802993ca32ea00dc04b001a08a403280c104aa44640858a4b064e0f0c8b6812b009a0294534801703e600a45c0801302fa10ec0e78e091c1a317c66c846708ca00ec00d40c1a2da2fe44e98115001a45b41258bf913a60dcc0528065002e013406080ff23e2004c0e78e0908ca07140b4819a82fb013c0ea8df7089e315207fd16d1796195a060c16b032d01968b6800d045234345fc89d306e60194052c0a90432455a032c22922da34345fc812b036e06a4006852300ca029422c406583aa37e2006c22902320954129916d001a01940db804b104a30648f881ea809704ac025406584520464129800d02560194025c34501960c8c025820720590196114811904a60034095916d0d7e030c1d28825183203c41f084b7070e019402682e90c41019608c8ff3009e07546ed8df31bfa37ec1438c5506661c9473a80ff1a66344409080c0801b0034114823b07be42a41a4832304ee3114833813c801b08a408c825322da1afc1ef90a90bf20d248c883231e660194229800d005905ce8b285eb027905be2fb813882c7005c01580030c4a01340b1407796d201da0b2c1c11e82063a0b1d22f2482038a02ec02b002e000c312800b039e15c401484ad09c63cda026c05d009a057e005857100523692026c05d0056000c00080170c4a01340d08af30f4e01f441781f902ae007a026c6250af6013200ac72f0e82005202ec0170056000c312805d245e032641f81a081433d5419487fc810b05740c781910ad246b433a80a1249d017602e80170056000c3128085016703bc0c8408580ba005c01580030c4a02cc9538085019102ce02e802b0006005c31280b3019303bc0d140b3810a41f437b856316d2007a042c0170026073c7d5407da54e004a02ec02b002e000c312858b245e005c0c787d50fd61eec760883f03420dcc0428013039e07140668d8d0a9500ae05981af0045005e00b90a304863b240b74017802e00ac0b98722802f03240c6815f00162ea400b90a304862cb40b74017819206340af800b00ba2ea403e801704ee46b40be415f82be058c851825b10063d540b7416382be1ebc02e40c9800605bc340862b03d23d0a02ec2092146058c015805d019206cc121820122fa05044258ba8819300ac10490a302c6090c064405d8412428c0b1802b04860174064c201028209cc0e58f4102dd01761218163005606345e8804f00ee07a40648164805705cc015801300ba08140b181cb036607840ec91990b7e13bc01684b500aa19fc28b8ea10ac61a6440187570415081630a8205041e0064851858302bd083e10290a30c2a000c76785b30e9d081602e802b002605cc10281d700161ebc0af40c986ae0322105cafb019108260b1819502be23ac064405da45e05ba015c61500ba00ac0b187eb1e8a08240ca815f22ca3c9c734402b80564904851402b8a82213c015818c80bb185402e81cb03ae01640f0c6152146090c0f08e3702dd017610585411752185400c815f05b6428c3d7818d00ba05ba106c67f11de044e08987fc841718540b18209032a46640af85b7005a0da42c3867f01ed082685181e1004b090c1004003800600920ffc00324f104ce0018132803f000c00f4041800601020e0c0030381027e001809e818f000c06341fd80061ba20fac0030fad00b6001802c83e3000c40641ed80064a0a0f5c003058907a6001833083c3000c38541d7800615820eac003069d074600182fa839f000c65b41cb8006240a0e3c0031229071600189ae837f000c90341bd80060baa0d9c00316f106c600188e2835b000c48541a580062e420d1c00315f906860018b308337000c5b7419180062bba0c7c00316ed06360018b88830b000c4fe4183800627120bec003161905ce001894282df000c5da416d80062ae20b1c00315a10586001889682bf000c59f415d80062c820acc003153105560018ad482a7000c5944151800622ea0a5c0031529051600189e2827b000c524413980062982098c003157d047e0018a74821f000c5184107800628fa071c0031419035e0018a6a81a3000c502402b8006004c872802a8193000c54340c59d42004a05bc503002502ce00080e280131e643d580de8007000c00440a78a061414336819b03e1023e87b8676811b080c009402794e6009a03ec0bb24d2176203cc4351d0a41b2036c70501d20ba40678135038610cc23a864309d61382034c1790d55019e2ac8012808f31340094045864e011c1064025808a00940098bb10c22)))) (q (q (ReplayFast.packedGroup 6 0x72401c4009811a043c0ca901b00060024000806c801302340108057007e1ff4004880080a700cc271808d007e159c0b081952036052c0418edd038e1ff440087990f56014c06f805680a7348c35481dd0202014a019c08d02c2065480d8003007e159c04b81c70136052c76e88010f5639e411d8245003e0fe40a789490066190401685eb021d026e0468161032a406c04b81c7013a00fc2b3809a813b13cc27581268137023414781f1007e206c6d34097811a065401f808306e61fac7288ec1012e41b4345859d08c619cc27c9192812f23bc0164083811a406c04180028113023480d81c6810703bc0a54065811a169c0e380411452102c0f88174808318b4046803f216e1fac3fe8ec100ca01040ca40658c5a00fc34887350faa1c7c3f58ec1216e1e4414188dd09fa0dcc0328fad1cd205d47cb837f0476040c1a9840f080605040a181470cba0dac04183d103922dec835821d0986039c04481930a6206b2041c2d1078e2bc43f8406586e600fc04681f3079a0f2c0e482d100ca000c316828302ea14ec3f587d516f6102c207840306b63b0438f906b0fe2065426180a30c024172032c08d2525015e04680d7032a406c02b80030bd600b202bc08d02da00fc0ca901b20da000c23185670c5a0a0c34888f71cc901062b3927b154a204c231864c807f01042da808d032a020c01f805700ca017426f892a810721541e883cf0cde476201fc08d032a00fc041809707422fec5f7803707a2031453487fa812f025c7de8064812f025c08b811901b202340ca809d0136406204ec3cf0137186432b409781e205ac1148a09002500fe01f805100b9023604b812b0006023400b858b013601040e88007079a19c402e846310890236046809b813602741748007079d027604b809b0256000c00b81d1000e470404e8465016502762c58844813707240958003012e026c2b3809d03a201345bd819a813b159c00380e9136e3a4401684630c6619fc4f090bc813704ac001862b000e026c00b8e910c661a543f5409b8256000c3158e6308ca42f2032c04100c9025e00382a302bd024607c8002810f10142f8407f8bb600b203dc281000501d602d8064809f106c02740718886013a036c5f7009d01ae21f804e80d3107c02740138ab6004a032c55d002501762af801280b711ec009405788fe004a02ac1e50025014624080128097079c009404183be004a01fc509002500ee04a809c8067178434340298a7a1ad2013d19903fe06fc29f8ab480433d54098401b829238da00cc18503820802008c2430305003e03d818e801b101c027400b850628a2003c00b02c6006c251802d000e1c141eb800d14960a7c1b08bd7228e04d408d81790b4618842c0847f039e372a006c01b0016003400c800706e60f441ea83d70e0a03b43238c4f0642015400781e701220044131806b188a0102007c00b00360064003870501da191c80d83d507ae2702003c01b001600644e989c3024a003c010820303f6001c24140218cca191a003c4a31a0e049434689c3005a00d40108505090242d415c80bf103214840e7838f015a001a007c00b13a6006c00c80cb053e0e8c33783c50c46313400787e2801b002c00d800d003300040e18029003201b40fd8099001e02a402d802701960e8c338819c804f016c04c80b9006e009c09780bc80330d84879400d801a1c141b9901b000618ac0c785690e2200fc0c2400d8036128c016800f000618ac09c80f30321002e00d800b001a0b5c00c84a31b9e00b4001803b0c56066c09c803301e601c40c840198032002c0eb803b80360034025401d89ca013a006c00b0036003480d84a3005a000c8b88589003a18ac0cd867f0066080c00980f70ace0d9401f8086806707043f38184803b000c251802d0cfe1fac3488ef51ca218cc4779089002619bc10183e9127d00360058277002e00640eb8033001a077c7518399052500360068105003900360058277002e00640eb8033003600341e8803b016a09b2019c00302ca1fdc019403b80320de4149401d8026006400581d700360f440e481cf037a201a005c00b0036003400e812b18b246448b881050caa029200ec01d09de00ec028801922e2002c7e88405030e01fc45b803680a300ec00b80190006189400d804b91e20c8a01dc01b203645c401d821701ca0f5c03480ce8077406c8b8801b0386003401d86710cd619bc1b9837b0222187c53e89c3061e0d348138045876204ca01dd01b00161d4c07a83d0803b00740958002803b013c00d801d002e128c2f4802c8053085c03680e4803b180401d401b803a006c18e82e907860864957401d85d200640eb88f100370ba400b83c705a20064001801b0026074c911863308c6195c09d92b680370ba4022801903ae000c00d804f002e0b94168800d0096000c00b82d1003a0cac04d802902dd012e1e98164808b006c02782e9078e003462c803b8016004c00b801900ba000c31287cf0f12000c5ee8033a4820342014c58b0c4a119406684070ee9006e17483c3003613bc10c84ac80370ba400b80190006162c31283c7068a025c168801b002e32ec86786330cae13d44128363002611940b2401b85d2005c00c80030b1618941728345012e0b44006801d00360f5c0618028803701d41d88d050035007618f829300ae011200dc0ef020d) (ReplayFast.packedGroup 6 0x31c039400580c20024001801500060184004800f006e057400080630016018405d800f000200240a884190006189400b80dd000a043406a8028806f0184004800f0342002c001848d105200dc41a856f09fe029c01f400b80060184004800b0092013a031c06b02e9013e00781a10c5a106458a817b0cd219b431985c300fd012600580030506078a005c061001207cc001815902620da4031800f0a1e3b2433a8f55249e04a411e81030ffa1cbc3a083291ea63d64588800b0092048c000814d009e1b7c493406180e2001c030800300ea06140a280838c5620fa03ac06100ea000c03dc25b100610547aa818e80eb01c400380610832000c00781a102ba18ac3e787eb01de3b040aa813d0bd601ec016803722f6017c00b407180c2019e03381c7155e48bc08f4067838e49040c14061801e0004038800f0002000c03683c9023d017e3458880808f003c05b804700ba158c02d8f430c4a005a02cc0050069012e5f6809f095100fe7338016806f02dc41a4035816e016c28e802580b60092018c10f023e04e40f6862f17d900be0348308804b02dc0334013806e012c0094023816e00d200dc0eb1dc900663488fad0e6a1d241ce400f80360064011800f0fd63d143e0874f06d24594012810902d9009600791650fda1e2c3f58f450f821d3c1b48ea5021204c200dc00f003600840174019801e0064003802e8047006c010802302a60da400c816d10a6035a011c01b0042003c01287eb0e9600fc018840b000646642df901b005a15ec00b81bf02a2034c011403f83ee27fc0484031907e0572012c01b001e00840129165005f48bc0d0402584ee16fc0f8401b803600bc018800f004900c60fe80111c6e04c2012c02500a900be00d816d01a2003c3e0874f04863da406b401b801e001c00d81530086034200dc007001e1f3c3c480190062434c0d04019801e20fa00ac2810279003e00a800f038e0064317816d0366006c0c181fd0262434c2b480110259006e2cb8021102a16e40ac84a30a5e09dc02f802c8033005400781b3038e165c5148019004216e40fa8277010d006600a800f145200fc00c400f802a006c007801703ae189c0d88023805e008c06288b2801f0054003800f00b20572007c06103e6180417e801500ea373c001862b033600fc2d9800f227a1fd43a7827b050209047c383e4801f0da41bf85b3215e1cb43fe82d1094617fc007802c80eb09dc030836906fe1cbc9284061802a01846e780030c56066c046818e80c3005413b8061030a18ac0018597233242bc10f802c80c3005402c818f1eaa3b243fe823b0d450166315901b0005006e00a80070036057431586270006406c00b401b803600540cd862b0c4e000c00b91991b9e00b413b8c5111dd006e00a856706d2006c001862b01f6063a00dc4fd23320834016401580360da404180030c4a005c00a802d094641b4168846300b60eec2b387470e921e7c4019234802b19fc02c801b0772020c0018625002e18b404480750d321ff4401872f0e8200543ab806120020f941f3827b05023faa03ac1c90ac6159c03a408980360da402c83b9077a3d1c42d874904ee050440188c11eaa022202cc01b011e020c0018625002e18b40b680f900b241b401685890cfe0da4356813080b3118c92b805a8037020c001862d00b205b400d815880b3020c0018625002e001c0a9809300b202ec02d84b2811f023c04180030c5a025c0ac816d011a04c204bc083000618b4047816d003704c4001862d0042006a047c007011e27fc049c145000e06846328152811f001c04787af0111023e0478ec91eaa19d411d82430ffa0d440688741017602c2047c083000602361b4856901f5021e85783030f61020e0fb8083010e02260d080e30b060692043c087165e0342043c4fb18ca051434081131ea9020e010901b002e18a4003816d0262006e0c18011003501962b3881b1c6900960a4802480c33d4c018838480af02dc13f4035806a004a029c2430289004e02e89c90025001e0958007011a000c00b862500a6015691780e280a7000c028c061002d011600e8bec8083058c003c0071c4a04ac04682e91d9626dc7489085079e190c338866b06f601440298041044a08b402a808703860c3c02240419d22190c712817917ae0104525405385d24772028c0e9005a001c765867f210a0dec7488633011a26dc712805101ca11b2028c1410cd60d9433882770f6e0e0c028872d0ace437a020c2e907960dec1e789b701b202ac757805117dd00fe0cd8149030900e60498016806b04bc0f7859f02cd00c60a2814902a500860469293001300240018021007e0104316815b244a159c3f687ab100e072486c83a0804302340ca8031007200fc2da8021006a19ac1b98bef0b3a128c836864110aa0fd453c4035811a0024001862d032a00e4018803f0b6a008414a881b0ace07c48368da108c60ec473284f9011d00c60168009000618b401f867f1ac9008601880350b4a008201cc0390083015c0018041001100e6000808d0b6a06540bb8005094641b417884790d9619a43388437238d00ce04c805c8017002c1bf4021806e0bc4156862309b217c2004c08d032a406c00180090042019402b4021806602340048a29003a05840ca808909c600fc2b3802105e201dc0e68bfe8043014c1b9803f07a2)) (q (ReplayFast.packedGroup 5 0xb40058a19002d002e80d8002801346640014007800a0084001800f000246642b3802d0cfe1fac3e0878f0f4e00bc59380e2800b000c00281a10d0213fc2b78ab51cca18cc23190c3004d001604080038022000c00d80048007001c00580090036000c09881a105064592005c0110036002c002c7eb0f1e00140c4400b800e000c00d86910e42002c098809f231e047a003c007001a006c00a400d803600340078b3b0031006e008800d0016000c007862b038e063c003815d01c200dc0c24011801a002c001800f016e006c315818f00222e4c01440118036000c315800b038e001c008815c8037003c006921f00ae007a00cd21f003d0036005801d001a063c0e08ec8801b007400d80030c56003400c80070d221fac02280391fa61d24728865903410076001806d001600c4001806d001604e4001862b0039006e001806d0016006c09c401d80120114064401b800616bc0368045023d0066001800d0016071c00e804a8023002c001807b00ce020c0c2400b8032002c00880e3004a060a008c0190022159c002800300360b648e58188804b00442b38005000618b43e78eb3216e1e4414191ff06fd006e098862d11190066003800b0022159c00c801b0116068200dc0e10d02014c78340198032001c00580110ace000c071814509fe1a041b485a916cd0066003800b002b005402a40118022003c00c8041016e072c02d802500ba29a400d803b095900460078019008202dc00180111e822c5409840118006003c00580b70032010458a80108033002c0078005003207fc0a281a105b21a043d387a90e5e1e4c51a852c8033002c001800f00321a0429f80e300b2014200cc00f008e0724588874910061a4434c86250ac6009400b40159f5a010c029400b802a002c004800f003200d432181368033003c000800b0012005415e8079000a206c2b38e0100ca07cc007850f0a7a062c0ab8d1d037606e40d38c7b1b1234fc01e80fd043604840a686db0dc21b8c35e8171030201ba00ac00b001e000400280bb0d62037461a803501aa206c2b3853d1c69002e0078001002e0134001862500120014007800b034201f43e787930311002e3128609245e04c2002c061001600143d78019002a002c03080090109006600c80a100050056030800b001e1064026805f001e018400c8015006f2cec014c129003d0066001818f0c56001400c8060802b00140058003005a01a4041818e800b0184005800900060054002800f034200b4034800102ba18ac0ff807702f606fc053851a802b0184004800f0342002c00183db02aa00540ab81ff1eaa46b43fe8277065223040ae4015876a) (q (ReplayFast.packedGroup 2 0x1400780b7000e1c8c0014007812a00ca000c0050006003c05b851b0002036a002c005000e18a40058016800f0014004800f02621a042b7800314e600048cc8723005a060c00382d88013000c80d81b2800f1ea43c9802e800b00142b38021000e22340714007800a00840038009001a14040c2400d8ace) (ReplayFast.packedGroup 1 0x8003001e406c015400180020024002800f016e001c00185b7203616fc2cd8599126e09c400980228013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34023 : (runProg 6 (evenMask 217) (s34023,get4 s34023 0) p34023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h31 h32 h44 h46 h48 h52 h63 h64 h84 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z677 u30 30) u46 46),Z5016,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1718,(R Z6771 u98 98),Z1718,Z1718⟩,⟨Z2719,(R Z7751 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z189,(R (R Z4184 u84 84) u124 124),Z189,Z189⟩,⟨(R u26 Z879 26),(R (R Z5181 u84 84) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1914,Z6875,Z1914,Z1914⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z341 7),(R Z4592 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,Z5483,Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z7076,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3456⟩,⟨⟨Z540,Z4849,Z540,Z540⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5739,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z7461 u98 98),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z5052 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z6797 u31 31),Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7798 u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4363 u124 124),Z268,Z268⟩,⟨Z940,(R Z5256 u124 124),Z940,Z940⟩,⟨Z1943,(R Z6897 u44 44),Z1943,Z1943⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z4643 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R Z5540 u124 124),Z1114,Z1114⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z7167 u44 44),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3534⟩,⟨⟨Z579,(R Z4899 u124 124),Z579,Z579⟩,⟨Z1385,(R Z5781 u124 124),Z1385,Z1385⟩,⟨(R u121 Z2548 121),(R Z7528 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z772 32),(R (R Z5106 u84 84) u107 107),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1822,Z6824,Z1822,Z1822⟩,(R u120 Z2852 120)⟩,⟨⟨Z296,(R Z4478 u107 107),Z296,Z296⟩,⟨Z976,Z5286,Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z6942 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨Z440,(R Z4715 u124 124),Z440,Z440⟩,⟨(R u71 Z1165 71),Z5657,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,(R Z7287 u44 44),Z2295,Z2295⟩,Z3591⟩,⟨⟨Z595,Z4932,Z595,Z595⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5833 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,(R Z7598 u31 31),Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5146 u84 84) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z6849 u31 31),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),(R Z4547 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,(R Z5452 u124 124),Z1051,Z1051⟩,⟨Z2024,(R Z7043 u28 28),Z2024,Z2024⟩,Z3417⟩,⟨⟨(R Z489 u90 90),(R (R Z4766 u84 84) u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u120 Z1224 120),(R Z5696 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2347 u125 125),(R Z7359 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩,⟨⟨Z637,Z4975,Z637,Z637⟩,⟨(R (R Z1604 u96 96) u127 127),Z6743,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2663 u116 116),(R (R Z7708 u44 44) u98 98),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3939 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z683,(R Z5024 u107 107),Z683,Z683⟩,⟨Z1726,Z6776,Z1726,Z1726⟩,⟨Z2729,(R Z7756 u28 28),Z2729,Z2729⟩⟩,⟨⟨Z194,Z4223,Z194,Z194⟩,⟨Z897,Z5210,Z897,Z897⟩,⟨Z1922,Z6885,Z1922,Z1922⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z361 71),(R Z4606 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1086,(R Z5497 u124 124),Z1086,Z1086⟩,⟨(R u121 Z2126 121),(R Z7091 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3501⟩,⟨⟨(R Z545 u107 107),(R Z4857 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5748 u124 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2509 57),Z7471,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R Z5062 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z6806,Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R (R Z7808 u44 44) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z272,(R Z4386 u107 107),Z272,Z272⟩,⟨Z954,Z5263,Z954,Z954⟩,⟨(R Z1950 u46 46),Z6920,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),Z4678,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5549 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2207,(R Z7211 u44 44),Z2207,Z2207⟩,Z3550⟩,⟨⟨Z583,(R (R Z4912 u84 84) u107 107),Z583,Z583⟩,⟨Z1391,(R Z5792 u107 107),Z1391,Z1391⟩,⟨(R u52 Z2561 52),(R Z7568 u28 28),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z785,(R (R Z5113 u84 84) u124 124),Z785,Z785⟩,⟨(R u52 Z1830 52),(R Z6831 u98 98),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u7 Z306 7),Z4498,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 Z983 52),Z5299,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1996 7),(R Z6978 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376⟩,⟨⟨(R u26 Z459 26),Z4739,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u71 Z1172 71),Z5666,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7298 u31 31),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨Z1490,(R Z5864 u124 124),Z1490,Z1490⟩,⟨Z2626,Z7612,Z2626,Z2626⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4151 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R Z5153 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z6853 u31 31),Z1893,Z1893⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),Z4560,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,Z5458,Z1058,Z1058⟩,⟨Z2057,(R Z7059 u31 31),Z2057,Z2057⟩,Z3427⟩,⟨⟨Z493,Z4802,Z493,Z493⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5711,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7413 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3649⟩,⟨⟨Z646,Z4994,Z646,Z646⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6751,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u52 Z2669 52),(R (R Z7735 u28 28) u31 31),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z5031,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1734,Z6786,Z1734,Z1734⟩,⟨(R Z2741 u61 61),(R (R Z7765 u28 28) u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z913 u84 84),Z5216,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,Z6889,Z1927,Z1927⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4616 u107 107) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1095,Z5524,Z1095,Z1095⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7129 u28 28) u98 98),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3512⟩,⟨⟨Z551,(R Z4868 u107 107),Z551,Z551⟩,⟨Z1369,(R (R Z5759 u107 107) u124 124),Z1369,Z1369⟩,⟨(R u57 Z2518 57),(R Z7491 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R (R Z5071 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R Z6810 u98 98),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2795 u56 56),(R Z7823 u44 44),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z288,Z4403,Z288,Z288⟩,⟨(R Z964 u84 84),Z5269,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6926,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R Z4688 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R Z5557 u107 107) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2213 u44 44),(R (R Z7248 u28 28) u31 31),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3566⟩,⟨⟨Z587,(R (R Z4919 u84 84) u124 124),Z587,Z587⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5805 u107 107) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u52 Z2576 52),(R (R Z7588 u28 28) u31 31),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5132 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1849,Z6836,Z1849,Z1849⟩,(R u128 (R u120 Z2913 120) 128)⟩,⟨⟨(R u7 Z316 7),Z4514,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R Z5308 u124 124),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R Z6993 u28 28) u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3384⟩,⟨⟨Z470,Z4746,Z470,Z470⟩,⟨Z1182,(R Z5674 u107 107),Z1182,Z1182⟩,⟨Z2332,(R Z7310 u28 28),Z2332,Z2332⟩,Z3616⟩,⟨⟨Z624,Z4961,Z624,Z624⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6723 u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2652,(R Z7639 u44 44),Z2652,Z2652⟩,Z3835⟩⟩,⟨⟨⟨Z163,(R Z4166 u84 84),Z163,Z163⟩,⟨(R u65 Z854 65),(R (R Z5160 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R (R Z6859 u44 44) u98 98),Z1898,Z1898⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z333 71),Z4571,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1067,Z5467,Z1067,Z1067⟩,⟨Z2069,Z7068,Z2069,Z2069⟩,Z3443⟩,⟨⟨Z514,(R Z4817 u107 107),Z514,Z514⟩,⟨(R u57 Z1250 57),(R Z5719 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7444 u28 28) u31 31),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3665⟩,⟨⟨Z651,(R Z5000 u124 124),Z651,Z651⟩,⟨(R u1 Z1666 1),(R Z6756 u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2676 52),(R (R Z7740 u28 28) u31 31),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z5043,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z6790,Z1765,Z1765⟩,⟨Z2761,(R (R Z7787 u31 31) u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4315,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,(R Z5233 u124 124),Z917,Z917⟩,⟨Z1934,(R Z6893 u98 98),Z1934,Z1934⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4635,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1102 u30 30),(R Z5533 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,(R Z7145 u98 98),Z2166,Z2166⟩,Z3524⟩,⟨⟨Z575,(R Z4881 u124 124),Z575,Z575⟩,⟨Z1375,Z5774,Z1375,Z1375⟩,⟨(R u121 Z2541 121),(R Z7518 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨Z754,(R Z5096 u84 84),Z754,Z754⟩,⟨(R Z1817 u107 107),Z6815,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2840 63),(R Z7837 u44 44),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z292,(R Z4415 u124 124),Z292,Z292⟩,⟨Z969,(R Z5275 u124 124),Z969,Z969⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352⟩,⟨⟨(R u65 Z428 65),(R Z4703 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R Z5575 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z7261 u31 31) u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3574⟩,⟨⟨Z591,Z4926,Z591,Z591⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7592 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3800⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4116 u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z811,(R (R Z5139 u84 84) u107 107),Z811,Z811⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6842 u28 28),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),Z4524,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1041,Z5446,Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z6998 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390⟩,⟨⟨Z481,(R Z4757 u84 84),Z481,Z481⟩,⟨Z1194,Z5683,Z1194,Z1194⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7353 u28 28) u31 31),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z629,(R Z4970 u107 107),Z629,Z629⟩,⟨(R Z1600 u96 96),Z6733,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2659,(R (R Z7688 u28 28) u31 31),Z2659,Z2659⟩,Z3854⟩⟩,⟨⟨⟨Z178,(R Z4172 u84 84),Z178,Z178⟩,⟨(R u26 Z869 26),(R Z5168 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1903,(R Z6865 u44 44),Z1903,Z1903⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R Z4582 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1074,(R Z5475 u107 107),Z1074,Z1074⟩,⟨Z2083,(R Z7072 u28 28),Z2083,Z2083⟩,Z3451⟩,⟨⟨Z519,Z4843,Z519,Z519⟩,⟨(R u121 Z1279 121),Z5726,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7448 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3675⟩,⟨⟨Z657,Z5007,Z657,Z657⟩,⟨(R u65 Z1701 65),Z6761,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2686 52),(R (R (R Z7744 u28 28) u44 44) u98 98),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z5017,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1720,Z6772,Z1720,Z1720⟩,⟨Z2722,(R Z7753 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R Z190 u84 84),Z4199,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u26 Z882 26),(R Z5183 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1919,(R Z6878 u44 44),Z1919,Z1919⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z342 7),(R Z4600 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1080,Z5484,Z1080,Z1080⟩,⟨(R u121 Z2115 121),Z7077,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3458⟩,⟨⟨(R Z541 u107 107),(R Z4850 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5741 u124 124),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R Z7464 u44 44) u98 98),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z723 7),(R Z5058 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6799,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7799 u44 44) u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R Z4364 u124 124),Z269,Z269⟩,⟨Z941,Z5258,Z941,Z941⟩,⟨(R Z1945 u46 46),Z6898,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3320⟩,⟨⟨(R u1 Z392 1),(R Z4644 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5545,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7192 u28 28),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3545⟩,⟨⟨Z580,(R Z4909 u84 84),Z580,Z580⟩,⟨Z1388,(R Z5784 u124 124),Z1388,Z1388⟩,⟨(R u121 Z2550 121),(R (R Z7535 u31 31) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z774 32) 48),(R Z5109 u84 84),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u52 Z1824 52),Z6826,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u120 Z2854 120)⟩,⟨⟨Z297,Z4482,Z297,Z297⟩,⟨(R u52 Z977 52),Z5287,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1992 7),(R Z6955 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨(R u26 Z450 26),(R Z4716 u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u71 Z1167 71),Z5659,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3593⟩,⟨⟨Z596,Z4933,Z596,Z596⟩,⟨Z1484,Z5853,Z1484,Z1484⟩,⟨(R u52 Z2619 52),(R Z7599 u31 31),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),(R Z5149 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6850 u31 31),Z1871,Z1871⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z326 71),(R Z4548 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,Z5454,Z1053,Z1053⟩,⟨Z2030,(R Z7049 u44 44),Z2030,Z2030⟩,Z3422⟩,⟨⟨(R Z490 u90 90),Z4770,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5700 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2401,(R Z7401 u28 28),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z638,(R Z4977 u124 124),Z638,Z638⟩,⟨(R Z1605 u127 127),(R Z6744 u44 44),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2664 u116 116),(R Z7714 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3966 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z689,(R Z5025 u107 107),Z689,Z689⟩,⟨Z1729,(R Z6783 u28 28),Z1729,Z1729⟩,⟨Z2731,(R (R Z7759 u28 28) u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z5211,Z909,Z909⟩,⟨Z1923,Z6886,Z1923,Z1923⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4613 u107 107) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R Z5501 u124 124),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3503⟩,⟨⟨Z546,Z4862,Z546,Z546⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5753 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),(R Z7483 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4043 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z740 71),(R Z5067 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,Z6807,Z1794,Z1794⟩,⟨(R u62 Z2789 62),(R Z7809 u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z285,Z4391,Z285,Z285⟩,⟨Z956,Z5264,Z956,Z956⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,Z3326⟩,⟨⟨(R u1 Z402 1),Z4680,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5551 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2209,(R Z7217 u28 28),Z2209,Z2209⟩,Z3551⟩,⟨⟨Z584,(R Z4915 u84 84),Z584,Z584⟩,⟨Z1392,(R (R Z5794 u107 107) u124 124),Z1392,Z1392⟩,⟨Z2566,(R Z7569 u31 31),Z2566,Z2566⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,(R Z5127 u84 84),Z795,Z795⟩,⟨Z1831,Z6832,Z1831,Z1831⟩,Z2863⟩,⟨⟨(R u7 Z308 7),(R Z4505 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u52 Z986 52),(R Z5301 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1997 7),Z6979,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R u26 Z460 26),Z4740,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u71 Z1174 71),Z5667,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7300,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z609,(R Z4957 u107 107),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z6713,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2630,Z7615,Z2630,Z2630⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5155 u84 84) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z6856 u98 98),Z1894,Z1894⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),Z4566,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z5459,Z1060,Z1060⟩,⟨(R u120 Z2059 120),Z7061,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3428⟩,⟨⟨Z499,(R Z4804 u107 107),Z499,Z499⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5712,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7414 u31 31),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3651⟩,⟨⟨Z647,Z4996,Z647,Z647⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z6752,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u52 Z2670 52),(R (R Z7736 u28 28) u31 31),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z5032,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1735,Z6787,Z1735,Z1735⟩,⟨(R Z2743 u61 61),(R (R Z7770 u31 31) u98 98),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5218,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1928,Z6890,Z1928,Z1928⟩,(R u63 Z3228 63)⟩,⟨⟨(R u71 Z366 71),Z4627,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1097 u30 30),Z5526,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7132 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3517⟩,⟨⟨Z557,(R Z4870 u107 107),Z557,Z557⟩,⟨Z1372,Z5762,Z1372,Z1372⟩,⟨(R u57 Z2522 57),Z7501,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),(R Z5090 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z6811,Z1814,Z1814⟩,⟨Z2825,Z7824,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4404,Z289,Z289⟩,⟨(R Z966 u84 84),Z5271,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6928 u44 44),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,Z3339⟩,⟨⟨(R u65 Z422 65),Z4695,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z5560,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2283,(R (R Z7249 u28 28) u98 98),Z2283,Z2283⟩,Z3568⟩,⟨⟨Z588,Z4922,Z588,Z588⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5809 u107 107) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2579,(R (R Z7589 u28 28) u98 98),Z2579,Z2579⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5133 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1851,(R (R Z6839 u28 28) u31 31),Z1851,Z1851⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z317 7),Z4515,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1030,Z5426,Z1030,Z1030⟩,⟨(R u71 Z2013 71),(R Z6995 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385⟩,⟨⟨Z473,Z4747,Z473,Z473⟩,⟨(R u32 Z1184 32),(R Z5675 u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2334,(R Z7312 u98 98),Z2334,Z2334⟩,Z3617⟩,⟨⟨Z625,Z4962,Z625,Z625⟩,⟨(R Z1499 u125 125),Z6725,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2655,(R (R Z7643 u28 28) u31 31),Z2655,Z2655⟩,Z3837⟩⟩,⟨⟨⟨Z164,(R Z4167 u84 84),Z164,Z164⟩,⟨(R u65 Z856 65),(R (R Z5161 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6860 u98 98),Z1899,Z1899⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z334,Z4572,Z334,Z334⟩,⟨Z1070,Z5469,Z1070,Z1070⟩,⟨(R u120 Z2072 120),Z7069,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3445⟩,⟨⟨Z515,(R Z4824 u124 124),Z515,Z515⟩,⟨(R u121 Z1274 121),(R Z5720 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7445 u28 28) u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3670⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2680 52),(R (R Z7741 u28 28) u98 98),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),(R Z5045 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z6793,Z1770,Z1770⟩,⟨Z2764,(R (R Z7791 u31 31) u44 44),Z2764,Z2764⟩⟩,⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z926,Z5252,Z926,Z926⟩,⟨Z1936,Z6894,Z1936,Z1936⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,Z5534,Z1103,Z1103⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z7148 u44 44) u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3525⟩,⟨⟨Z576,Z4889,Z576,Z576⟩,⟨Z1376,Z5775,Z1376,Z1376⟩,⟨(R u121 Z2542 121),(R (R Z7522 u28 28) u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R Z5097 u84 84),Z758,Z758⟩,⟨Z1818,(R Z6820 u31 31),Z1818,Z1818⟩,⟨(R u63 Z2842 63),(R Z7843 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z293,(R Z4416 u124 124),Z293,Z293⟩,⟨Z971,(R Z5277 u107 107),Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z6937 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R Z4704 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5577,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7265 u98 98),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3575⟩,⟨⟨Z592,Z4927,Z592,Z592⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5826 u124 124),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R Z7593 u28 28) u44 44),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),Z88,Z88⟩,⟨(R u1 Z814 1),(R Z5142 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1866 u98 98),(R Z6843 u28 28),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z321 71),Z4531,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5448,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z7009 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412⟩,⟨⟨Z484,(R Z4760 u84 84),Z484,Z484⟩,⟨(R u32 Z1196 32),(R Z5685 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7354 u28 28) u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3632⟩,⟨⟨Z631,Z4971,Z631,Z631⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6738 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2660 u116 116),(R (R Z7689 u28 28) u98 98),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨Z182,(R Z4176 u84 84),Z182,Z182⟩,⟨(R u26 Z873 26),(R (R Z5170 u84 84) u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1905,Z6866,Z1905,Z1905⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z338 7),(R Z4583 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1075,(R Z5477 u107 107),Z1075,Z1075⟩,⟨(R u57 Z2086 57),(R Z7073 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3452⟩,⟨⟨Z522,Z4844,Z522,Z522⟩,⟨(R u121 Z1280 121),Z5728,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7449 u28 28) u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3677⟩,⟨⟨Z663,Z5008,Z663,Z663⟩,⟨(R u65 Z1703 65),Z6766,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u52 Z2689 52) u56 56),(R (R Z7745 u28 28) u98 98),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3899,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z679,(R Z5019 u124 124),Z679,Z679⟩,⟨Z1723,Z6773,Z1723,Z1723⟩,⟨Z2723,(R Z7754 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R Z191 u84 84),Z4211,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 Z884 26),(R (R Z5185 u84 84) u124 124),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1920,Z6882,Z1920,Z1920⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z343 7),(R Z4602 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,(R Z5486 u124 124),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z7078 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3491⟩,⟨⟨(R Z543 u107 107),Z4853,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5743,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z7465 u98 98),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),(R Z5059 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,Z6800,Z1789,Z1789⟩,⟨(R u62 Z2777 62),(R Z7800 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,Z4379,Z270,Z270⟩,⟨Z942,Z5260,Z942,Z942⟩,⟨(R Z1948 u46 46),Z6900,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3321⟩,⟨⟨(R u1 Z395 1),Z4675,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1125 u118 118),Z5546,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2202,(R Z7198 u44 44),Z2202,Z2202⟩,Z3546⟩,⟨⟨Z581,(R Z4910 u84 84),Z581,Z581⟩,⟨Z1389,(R Z5790 u107 107),Z1389,Z1389⟩,⟨(R u121 Z2551 121),(R Z7543 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z5110 u84 84),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1825,(R Z6829 u28 28),Z1825,Z1825⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z304 7),Z4494,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 Z980 52),Z5288,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨(R u26 Z452 26),(R Z4733 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u71 Z1169 71),(R Z5661 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2313,Z7295,Z2313,Z2313⟩,Z3594⟩,⟨⟨Z597,(R Z4935 u124 124),Z597,Z597⟩,⟨Z1485,(R Z5855 u124 124),Z1485,Z1485⟩,⟨(R u52 Z2620 52),(R Z7602 u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R Z5151 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z6851 u31 31),Z1879,Z1879⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),(R Z4554 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,(R Z5455 u107 107),Z1054,Z1054⟩,⟨(R u48 Z2041 48),Z7055,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3424⟩,⟨⟨(R Z491 u90 90),Z4778,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1235,(R Z5703 u124 124),Z1235,Z1235⟩,⟨(R u48 Z2402 48),(R Z7402 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645⟩,⟨⟨Z641,Z4992,Z641,Z641⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z6745,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2665,(R (R (R Z7733 u28 28) u31 31) u98 98),Z2665,Z2665⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3967 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z700 u110 110),(R (R Z5027 u107 107) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1731,(R Z6784 u31 31),Z1731,Z1731⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4232,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5213 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4614 u107 107) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1089,(R Z5504 u124 124),Z1089,Z1089⟩,⟨(R Z2131 u107 107),Z7104,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3505⟩,⟨⟨Z547,Z4863,Z547,Z547⟩,⟨(R Z1365 u28 28),(R Z5755 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2515 57),Z7487,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4044 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R Z6808 u28 28),Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R (R Z7812 u44 44) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z286,Z4399,Z286,Z286⟩,⟨Z958,(R Z5266 u124 124),Z958,Z958⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6923 u31 31),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R Z4686 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,(R Z5553 u107 107),Z1129,Z1129⟩,⟨(R Z2210 u44 44),(R Z7218 u31 31),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3563⟩,⟨⟨Z585,(R Z4916 u84 84),Z585,Z585⟩,⟨Z1393,(R Z5802 u107 107),Z1393,Z1393⟩,⟨(R u52 Z2572 52),(R Z7578 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z805 u96 96),(R Z5128 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u52 Z1834 52),Z6833,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z314 7),(R Z4506 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 Z989 52),Z5303,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2007 71),(R Z6988 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3380⟩,⟨⟨Z462,Z4743,Z462,Z462⟩,⟨(R u71 Z1175 71),(R Z5670 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7301,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z620,Z4958,Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z6714,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2632,Z7622,Z2632,Z2632⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R Z4159 u84 84),Z141,Z141⟩,⟨(R u65 Z851 65),(R (R Z5157 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z6857 u98 98),Z1895,Z1895⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),Z4567,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1062,Z5460,Z1062,Z1062⟩,⟨(R u120 Z2062 120),Z7062,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3430⟩,⟨⟨Z503,Z4807,Z503,Z503⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5713,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7424 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3661⟩,⟨⟨Z649,Z4997,Z649,Z649⟩,⟨Z1659,(R Z6754 u28 28),Z1659,Z1659⟩,⟨(R u52 Z2674 52),(R (R (R Z7737 u28 28) u31 31) u44 44),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z5034 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1736,Z6788,Z1736,Z1736⟩,⟨(R Z2744 u61 61),(R (R (R Z7772 u31 31) u44 44) u98 98),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4247 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z915 u90 90),(R Z5220 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1930,(R Z6891 u28 28),Z1930,Z1930⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4628,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1098 u30 30),Z5528,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7133 u28 28) u44 44),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3519⟩,⟨⟨Z573,(R Z4871 u107 107),Z573,Z573⟩,⟨Z1373,Z5764,Z1373,Z1373⟩,⟨(R u121 Z2535 121),(R Z7508 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4074,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R Z5091 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z6812,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2836 63),(R Z7827 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z290,Z4407,Z290,Z290⟩,⟨(R Z967 u84 84),Z5272,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6933,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3341⟩,⟨⟨(R u65 Z424 65),Z4696,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5564 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z7253 u28 28) u44 44),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3570⟩,⟨⟨Z589,Z4923,Z589,Z589⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5812 u107 107) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2585 u58 58),(R Z7590 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4114 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5136 u84 84) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1853,(R (R Z6840 u28 28) u98 98),Z1853,Z1853⟩,(R u128 (R u120 Z2924 120) 128)⟩,⟨⟨(R u71 Z318 71),(R Z4519 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R Z5429 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z6996 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386⟩,⟨⟨Z477,(R Z4749 u124 124),Z477,Z477⟩,⟨(R u32 Z1187 32),(R Z5676 u107 107),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2336,(R Z7322 u28 28),Z2336,Z2336⟩,Z3618⟩,⟨⟨Z626,(R Z4964 u124 124),Z626,Z626⟩,⟨Z1590,Z6726,Z1590,Z1590⟩,⟨Z2656,(R (R Z7648 u28 28) u44 44),Z2656,Z2656⟩,Z3840⟩⟩,⟨⟨⟨Z165,(R Z4168 u84 84),Z165,Z165⟩,⟨Z859,(R (R (R Z5163 u84 84) u107 107) u124 124),Z859,Z859⟩,⟨Z1900,Z6863,Z1900,Z1900⟩,Z3018⟩,⟨⟨(R u7 Z335 7),Z4574,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,(R Z5471 u124 124),Z1072,Z1072⟩,⟨(R u120 Z2075 120),Z7070,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3446⟩,⟨⟨Z517,Z4839,Z517,Z517⟩,⟨(R u121 Z1276 121),(R Z5721 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7446 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3671⟩,⟨⟨Z653,(R Z5003 u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6758,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2681 52),(R (R Z7742 u28 28) u98 98),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z714 7),Z5047,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,Z6795,Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7793 u31 31) u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z265,(R Z4335 u107 107),Z265,Z265⟩,⟨Z932,Z5253,Z932,Z932⟩,⟨Z1937,Z6895,Z1937,Z1937⟩,Z3317⟩,⟨⟨Z386,(R Z4641 u124 124),Z386,Z386⟩,⟨Z1105,Z5537,Z1105,Z1105⟩,⟨(R (R Z2185 u110 110) u122 122),Z7155,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3528⟩,⟨⟨Z577,(R Z4892 u124 124),Z577,Z577⟩,⟨Z1378,(R Z5777 u124 124),Z1378,Z1378⟩,⟨(R u121 Z2544 121),(R Z7526 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5098 u84 84),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1819,Z6822,Z1819,Z1819⟩,(R u63 Z2843 63)⟩,⟨⟨Z294,Z4470,Z294,Z294⟩,⟨Z973,(R Z5279 u107 107),Z973,Z973⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R Z4713 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R Z5579 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z7268 u44 44) u98 98),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3579⟩,⟨⟨Z593,(R Z4928 u107 107),Z593,Z593⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5828,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7594 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4135 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R Z5143 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6844 u28 28) u44 44),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),Z4535,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z5449,Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z7012 u44 44) u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3413⟩,⟨⟨(R Z487 u90 90),(R Z4762 u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1205 u56 56),Z5693,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7357 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3633⟩,⟨⟨Z632,Z4973,Z632,Z632⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6740 u98 98),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2661 u116 116),(R (R Z7693 u28 28) u44 44),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨Z185,(R (R Z4182 u84 84) u124 124),Z185,Z185⟩,⟨(R u26 Z875 26),(R Z5178 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1908,Z6871,Z1908,Z1908⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),(R Z4584 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R (R Z5479 u107 107) u124 124),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z7074 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454⟩,⟨⟨Z525,Z4845,Z525,Z525⟩,⟨(R Z1282 u90 90),(R Z5730 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2463 48),(R Z7450 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3689⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5010 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6767,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u52 Z2691 52) u56 56),(R (R Z7747 u28 28) u98 98),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z680,(R Z5023 u107 107),Z680,Z680⟩,⟨Z1724,Z6774,Z1724,Z1724⟩,⟨Z2725,(R (R Z7755 u28 28) u44 44),Z2725,Z2725⟩⟩,⟨⟨(R Z192 u84 84),Z4215,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z887,(R (R Z5188 u84 84) u124 124),Z887,Z887⟩,⟨Z1921,Z6884,Z1921,Z1921⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z344 7),(R Z4603 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1083,Z5495,Z1083,Z1083⟩,⟨(R u121 Z2119 121),Z7079,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R Z544 u107 107),Z4854,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R Z5745 u124 124),Z1341,Z1341⟩,⟨Z2507,(R Z7470 u44 44),Z2507,Z2507⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),(R Z5061 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,Z6801,Z1790,Z1790⟩,⟨(R u62 Z2780 62),(R Z7802 u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z271,Z4383,Z271,Z271⟩,⟨Z943,Z5262,Z943,Z943⟩,⟨(R Z1949 u46 46),Z6919,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3322⟩,⟨⟨(R u1 Z396 1),Z4676,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5547,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2204,Z7199,Z2204,Z2204⟩,Z3547⟩,⟨⟨Z582,(R Z4911 u84 84),Z582,Z582⟩,⟨Z1390,(R Z5791 u107 107),Z1390,Z1390⟩,⟨Z2560,Z7558,Z2560,Z2560⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5111 u84 84),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u52 Z1828 52),(R Z6830 u31 31),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 Z305 7),Z4496,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z982,(R Z5290 u124 124),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z6962 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R u26 Z456 26),Z4734,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u71 Z1171 71),(R Z5663 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7297 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z598,Z4954,Z598,Z598⟩,⟨Z1487,(R Z5858 u124 124),Z1487,Z1487⟩,⟨(R u52 Z2623 52),(R Z7605 u98 98),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),(R Z5152 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R Z6852 u31 31) u44 44),Z1885,Z1885⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),Z4559,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,Z5456,Z1056,Z1056⟩,⟨(R Z2053 u56 56),Z7056,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3425⟩,⟨⟨(R Z492 u90 90),(R Z4782 u124 124),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5708 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7407 u44 44),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3647⟩,⟨⟨Z644,(R Z4993 u107 107),Z644,Z644⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z6748,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u52 Z2668 52),(R (R Z7734 u28 28) u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3974,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z5030,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1732,(R Z6785 u98 98),Z1732,Z1732⟩,⟨(R Z2740 u61 61),(R (R Z7763 u28 28) u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4235,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z5214,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z6888,Z1925,Z1925⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4615 u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1092,(R Z5523 u107 107),Z1092,Z1092⟩,⟨Z2136,(R (R Z7128 u28 28) u31 31),Z2136,Z2136⟩,Z3506⟩,⟨⟨Z548,(R Z4866 u124 124),Z548,Z548⟩,⟨Z1368,(R Z5757 u107 107),Z1368,Z1368⟩,⟨(R u57 Z2516 57),Z7490,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),(R Z5069 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,(R Z6809 u31 31),Z1803,Z1803⟩,⟨(R u62 Z2792 62),Z7822,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z287,Z4400,Z287,Z287⟩,⟨Z961,(R Z5268 u107 107),Z961,Z961⟩,⟨(R (R Z1973 u98 98) u118 118),Z6925,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4687 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5555 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2212 u44 44),Z7224,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3564⟩,⟨⟨Z586,(R Z4917 u84 84),Z586,Z586⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5803 u107 107),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u52 Z2573 52),Z7585,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z806 u112 112),(R (R Z5129 u84 84) u107 107),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u52 Z1837 52),Z6834,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u128 (R u120 Z2912 120) 128)⟩,⟨⟨(R u7 Z315 7),(R Z4508 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z991 u28 28),(R Z5305 u124 124),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u71 Z2010 71),(R (R Z6992 u28 28) u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3382⟩,⟨⟨Z467,Z4745,Z467,Z467⟩,⟨Z1177,(R Z5672 u107 107),Z1177,Z1177⟩,⟨(R Z2321 u61 61),(R Z7303 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3615⟩,⟨⟨Z621,Z4960,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6722 u31 31),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2651,Z7631,Z2651,Z2651⟩,Z3833⟩⟩,⟨⟨⟨Z162,(R Z4160 u84 84),Z162,Z162⟩,⟨(R u65 Z853 65),(R (R Z5159 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z6858 u98 98),Z1897,Z1897⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),Z4568,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1064,(R Z5462 u124 124),Z1064,Z1064⟩,⟨(R u120 Z2068 120),(R Z7064 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3441⟩,⟨⟨Z512,(R Z4811 u124 124),Z512,Z512⟩,⟨(R u57 Z1248 57),(R Z5715 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2413 63),(R Z7434 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3663⟩,⟨⟨Z650,Z4998,Z650,Z650⟩,⟨(R u1 Z1663 1),(R Z6755 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2675 52),(R (R Z7738 u28 28) u31 31),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,Z5042,Z705,Z705⟩,⟨Z1738,(R Z6789 u44 44),Z1738,Z1738⟩,⟨(R Z2745 u61 61),(R Z7779 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z5230,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z6892 u31 31),Z1931,Z1931⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1101 u30 30),(R Z5530 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7134 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3521⟩,⟨⟨Z574,(R (R Z4874 u107 107) u124 124),Z574,Z574⟩,⟨Z1374,(R Z5766 u124 124),Z1374,Z1374⟩,⟨(R u121 Z2538 121),(R Z7512 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4079,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z751 71),(R Z5094 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),Z6813,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2838,Z7831,Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4414 u124 124),Z291,Z291⟩,⟨(R Z968 u84 84),Z5273,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z6934,Z1977,Z1977⟩,Z3351⟩,⟨⟨(R u65 Z427 65),(R Z4702 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5573,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z7254 u28 28),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3572⟩,⟨⟨Z590,Z4925,Z590,Z590⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5823,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7591 u28 28),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4115 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5138 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1862,(R Z6841 u28 28),Z1862,Z1862⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨⟨(R u71 Z319 71),Z4523,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1038,(R Z5445 u107 107),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R (R Z6997 u28 28) u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388⟩,⟨⟨Z479,(R Z4756 u84 84),Z479,Z479⟩,⟨(R u32 Z1193 32),(R (R Z5678 u107 107) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2339,(R Z7323 u31 31),Z2339,Z2339⟩,Z3619⟩,⟨⟨Z628,Z4967,Z628,Z628⟩,⟨Z1591,Z6728,Z1591,Z1591⟩,⟨Z2658,(R Z7674 u44 44),Z2658,Z2658⟩,Z3841⟩⟩,⟨⟨⟨Z166,(R Z4170 u84 84),Z166,Z166⟩,⟨Z864,(R Z5167 u84 84),Z864,Z864⟩,⟨Z1902,Z6864,Z1902,Z1902⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z4575,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,(R Z5473 u107 107),Z1073,Z1073⟩,⟨(R Z2078 u112 112),Z7071,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3449⟩,⟨⟨Z518,(R Z4840 u107 107),Z518,Z518⟩,⟨(R u121 Z1277 121),(R (R Z5723 u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7447 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3672⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z6760 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2682 52),(R (R Z7743 u28 28) u98 98),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z716 7),(R Z5049 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z6796 u28 28),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7797 u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4347,Z267,Z267⟩,⟨Z938,Z5254,Z938,Z938⟩,⟨Z1940,Z6896,Z1940,Z1940⟩,Z3318⟩,⟨⟨Z387,(R Z4642 u124 124),Z387,Z387⟩,⟨Z1108,Z5538,Z1108,Z1108⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7163 u44 44),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3531⟩,⟨⟨Z578,(R Z4896 u124 124),Z578,Z578⟩,⟨Z1384,Z5779,Z1384,Z1384⟩,⟨(R u121 Z2547 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 Z771 48),(R (R Z5100 u84 84) u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u52 Z1821 52),Z6823,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2848 u56 56)⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨(R u52 Z974 52),(R (R Z5283 u107 107) u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1987 7),Z6940,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨Z436,(R Z4714 u124 124),Z436,Z436⟩,⟨(R u71 Z1163 71),(R Z5582 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7275,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3589⟩,⟨⟨Z594,Z4931,Z594,Z594⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5830 u124 124),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7596 u28 28),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z819 1),(R Z5144 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6845 u28 28),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z324 71),Z4536,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,Z5450,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z7031 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3415⟩,⟨⟨Z488,(R Z4763 u84 84),Z488,Z488⟩,⟨(R u120 Z1212 120),Z5694,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7358 u28 28) u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3635⟩,⟨⟨Z635,Z4974,Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z6741,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2662 u116 116),(R (R Z7701 u31 31) u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4183 u84 84) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z877,(R Z5179 u84 84),Z877,Z877⟩,⟨Z1911,(R Z6874 u44 44),Z1911,Z1911⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z340 7),(R Z4590 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5482,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z7075,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3455⟩,⟨⟨Z531,(R Z4847 u124 124),Z531,Z531⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5738,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z7454 u31 31),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,Z3690⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5015,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1706 u98 98),(R Z6770 u31 31),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R u52 Z2692 52) u56 56),(R (R Z7750 u28 28) u44 44),(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34023 ok34023)
