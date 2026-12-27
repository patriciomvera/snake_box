import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s38003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 909828290939273254) (lf 57349)) (node (lf 1335331) (lf 1116994970222805003) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1117015860944044084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305037) (lf 6494019600652427411464) (lf 15101305037) (lf 15101305037))) (node (node (lf 4899151881) (lf 3350935) (lf 1071975470918910040) (lf 4899151881)) (node (lf 12550791339) (lf 981870486713761816) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 119853479051328) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 828744804203675660) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473609) (lf 3457381) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 9150359765465805717532) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 6494001592850987663380) (lf 1941677) (lf 1941677))) (node (node (lf 50031738740763) (lf 954848888546885643) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221098) (lf 1035922479140831276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967054487) (lf 1103509466014089296) (lf 14967054487) (lf 14967054487)) (node (lf 2023607) (lf 7453232287984164061210) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1204357) (lf 3490073) (lf 7674638261661448142890) (lf 1204357)) (node (lf 3557072931) (lf 136347495432203) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453701) (lf 1116992771199598646) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321375) (lf 972878683709308936) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3260743) (lf 8560199085085080240196) (lf 1155085)) (node (lf 97318390292645) (lf 102258474123288) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 9150593976835685220424) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 828752500785184780) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 837755296893321244) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1103496267982045206) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315726385) (lf 972878684514615316) (lf 7315726385) (lf 7315726385))) (node (node (lf 1286173) (lf 981879286095626284) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 981879283478380588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108007568218308758) (lf 8781280757807751200776) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 25502318700) (lf 7969903251635556663322) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 100617059360931) (lf 981896874993221643) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333810761) (lf 918836583665762362) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248821471) (lf 7674737322161552801800) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046286980976582794) (lf 3244369) (lf 8191327260602071187536) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 1116994970222805016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 8486484175180238897236) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 7969786150348663422988) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 7822338307344378200092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 1103490771497566246) (lf 1745107) (lf 1745107)) (node (lf 679987) (lf 7969930269934786052116) (lf 679987) (lf 679987))) (node (node (lf 12684861589) (lf 119856096297012) (lf 12684861589) (lf 12684861589)) (node (lf 5033746499) (lf 102261292744756) (lf 5033746499) (lf 5033746499)) (node (lf 15101272277) (lf 7010438362724686807048) (lf 15101272277) (lf 15101272277)) (node (lf 210014640521278) (lf 828759099465662500) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 1044939579503476798) (lf 13221666949)) (node (lf 7046832165) (lf 1117012562409111563) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013061) (lf 1035930175722520634) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 3490139) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 116554944118808) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 1103466580228128776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040878251) (lf 8560199054298754662412) (lf 16040878251) (lf 16040878251))) (node (node (lf 10256524826167014998022) (lf 119852807421959) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644513974) (lf 94562295382060) (lf 16644513974) (lf 16644513974)) (node (lf 119311307530437) (lf 134703463465030) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 855785094336987158) (lf 958549) (lf 958549))) (node (node (lf 1564831) (lf 1008906378532012043) (lf 1564831) (lf 1564831)) (node (lf 55530505183301) (lf 1117002666804314164) (lf 55530505183301) (lf 55530505183301)) (node (lf 1558295504352788506) (lf 7231862342004387381256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 3195157) (lf 1044936279760633894) (lf 548869)) (node (lf 3422871587) (lf 112155286831115) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 837769590544482358) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 7010555456314998652936) (lf 14832738461) (lf 14832738461))) (node (node (lf 900799099506311300) (lf 3473729) (lf 7969876249829001691198) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1116978477548142616) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 1117015860944044096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805324288199) (lf 6125012663782550487052) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731940489) (lf 3424615) (lf 9731940489) (lf 9731940489)) (node (lf 11879694508) (lf 900805692213329948) (lf 11879694508) (lf 11879694508)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 909391) (lf 828755799856988180) (lf 909391) (lf 909391))) (node (node (lf 85232590957989897410068490) (lf 1035913683047514123) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 900814490185564204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005383) (lf 1103512766159634536) (lf 14967005383) (lf 14967005383)) (node (lf 1693419988264583256) (lf 7674638252865355120666) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1204359) (lf 3244315) (lf 8781623050071129653290) (lf 1204359)) (node (lf 6778429477) (lf 954873081225707592) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852103) (lf 9150503894947532996662) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 7305766411889671651336) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3162443) (lf 8191327254005001420868) (lf 95117487743109)) (node (lf 95119232770189) (lf 119852807651352) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8043735291414593568844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 828753600296828940) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 8486340029205837201436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322191048) (lf 1103473179177041956) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657385143260479536) (lf 7969849205141493235732) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 156132597514252) (lf 1035922479140667403) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015844192430) (lf 1035922479141126188) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332287332377) (lf 828743704423596040) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 8191327230915257237530) (lf 2105533) (lf 2105533)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 8191246178216592326704) (lf 4630618117)) (node (lf 819750800901554310) (lf 1117004865827602443) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485877768) (lf 1035930175722225722) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17248821465) (lf 7674755336560062316552) (lf 17248821465) (lf 17248821465))) (node (node (lf 647185) (lf 3424597) (lf 8781695132953935151192) (lf 647185)) (node (lf 1433647) (lf 6711410712) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 9150593983432754987092) (lf 121510062301381) (lf 121510062301381)) (node (lf 991337) (lf 909828289194442764) (lf 991337) (lf 991337))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 8043735265026314502172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794259) (lf 101166881873968) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 8191327227616722354196) (lf 2007251) (lf 2007251))) (node (node (lf 103914386137229) (lf 9328951348) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 112155286831156) (lf 13624713411) (lf 13624713411)) (node (lf 16711950553) (lf 6125012661583527231496) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7453277329477995986980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73735) (lf 3506485) (lf 936856486981271620) (lf 73735)) (node (lf 1333122667527831560) (lf 1117015860944044043) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 119310502109321) (lf 981894675969933376) (lf 119310502109321) (lf 119310502109321)) (node (lf 107598678058756990325784612) (lf 7010429357724455305228) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695883) (lf 3277151) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 119853479051288) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 130857723248810) (lf 8560262104693537964044) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10671546515) (lf 6711083019) (lf 10671546515) (lf 10671546515)) (node (lf 2031801) (lf 94564711301164) (lf 2031801) (lf 2031801)) (node (lf 119311307415701) (lf 134706147819630) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7674701301061115166742) (lf 2023543) (lf 2023543))) (node (node (lf 14966579355) (lf 102258876825611) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1117004865827602484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245066907) (lf 7969732104954111623176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 8781587017975575740452) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 7969876236634862157862) (lf 286731)) (node (lf 12013838499) (lf 119856096297024) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 8043618185729653817398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6510338079) (lf 7674638242969750470664) (lf 6510338079) (lf 6510338079))) (node (node (lf 106507) (lf 3178821) (lf 8560226103384309628990) (lf 106507)) (node (lf 59926672416805) (lf 900814488306286616) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980291) (lf 918844281857867848) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526567) (lf 7305604284502109274124) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187977) (lf 3408241) (lf 1187977) (lf 1187977)) (node (lf 11879678096) (lf 1008892084880834588) (lf 11879678096) (lf 11879678096)) (node (lf 5436448841) (lf 1103472078591655956) (lf 5436448841) (lf 5436448841)) (node (lf 131407076245678) (lf 7010555462912068419604) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407060603027) (lf 837764092583575563) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916332482716) (lf 918828888695078956) (lf 103916332482716) (lf 103916332482716)) (node (lf 14966907031) (lf 6272523563778688778248) (lf 14966907031) (lf 14966907031)) (node (lf 141303956185273) (lf 1044936278955327514) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 3375389) (lf 936849889374634032) (lf 1335435)) (node (lf 94569074278532) (lf 109957874253835) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 8265123229802647207990) (lf 48933166964745) (lf 48933166964745)) (node (lf 193520556818512) (lf 8781505937789120135176) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 112711552868493) (lf 3375437) (lf 7969930297422576746566) (lf 112711552868493)) (node (lf 97318390243469) (lf 837769590141796376) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 981896875664425036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121032807) (lf 828755799320117260) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 954848888547180572) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 1103490771363348516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 7969876226739257507860) (lf 974965) (lf 974965))) (node (node (lf 10537361549) (lf 100059182432267) (lf 10537361549) (lf 10537361549)) (node (lf 860289795624386718) (lf 981884780365135924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526963769417) (lf 7674512142180183867400) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 7305658340891777351716) (lf 1941725) (lf 1941725)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 7969930285327948841008) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 116554944118795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 9150485882748046737466) (lf 128106595147973) (lf 128106595147973)) (node (lf 6913040483) (lf 8560226073697495678984) (lf 6913040483) (lf 6913040483))) (node (node (lf 647179) (lf 3178841) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1008916274136809496) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 1035947767908565082) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093896) (lf 7453340366678639755276) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 85771907383428) (lf 9059893259) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505322663) (lf 9150539909450900865052) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 1103490772168654896) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 6125057705276382412822) (lf 2023603) (lf 2023603))) (node (node (lf 2080595991) (lf 136348770959412) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 6711410740) (lf 14161600707) (lf 14161600707)) (node (lf 136903762026697) (lf 7453178234893030866952) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260675) (lf 8560081973902582349860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122439) (lf 3424567) (lf 1044943977549987910) (lf 1122439)) (node (lf 10994520702001000833034) (lf 1117019160485757030) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128107132035209) (lf 981896874993221696) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029942616135) (lf 7674512144379207122956) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1117015860944044056) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 828744804740546580) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 774704900767711243) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 819749696892747820) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9002984002601856041108) (lf 1103500669115629636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974951) (lf 7674755344256643710998) (lf 974951) (lf 974951))) (node (node (lf 15100797085) (lf 918836583665713163) (lf 15100797085) (lf 15100797085)) (node (lf 117111478853827) (lf 1035944469373550644) (lf 117111478853827) (lf 117111478853827)) (node (lf 999920078253867162) (lf 828753600028393480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 7010555472807673069606) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 7969930279830390702118) (lf 548899)) (node (lf 15235080355) (lf 9328951360) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 900819985864589366) (lf 13893165251) (lf 13893165251)) (node (lf 15101321435) (lf 855785093397463048) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155211) (lf 3342661) (lf 8191246189211708604484) (lf 1155211)) (node (lf 90673421184014633310388236) (lf 1008900880973791256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 9150539933640156676168) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 8191048000041778364428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1712273) (lf 3506545) (lf 1712273) (lf 1712273)) (node (lf 3557187603) (lf 6863008536317934354460) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 1103509461987557396) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449944145) (lf 855785094202769428) (lf 7449944145) (lf 7449944145))) (node (node (lf 8043492070650799079562) (lf 900814488306286603) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592311) (lf 954857685714108460) (lf 4362592311) (lf 4362592311)) (node (lf 999917878626533526) (lf 7305541231908302716936) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9445854497302812360888) (lf 7674728324857902694426) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 3490077) (lf 7674701315354766327856) (lf 1597603)) (node (lf 1368103) (lf 1117002667811340360) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9150593966940080570422) (lf 44535120437257) (lf 44535120437257)) (node (lf 123710025179345) (lf 7969876220142187741192) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552966797) (lf 3490125) (lf 8560262136579375169606) (lf 112711552966797)) (node (lf 103915460010125) (lf 102258876825624) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 1035940071327170636) (lf 121510062301387) (lf 121510062301387)) (node (lf 7047274569) (lf 8191120057635816423436) (lf 7047274569) (lf 7047274569))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1116978477548437532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933443) (lf 1103512761596231716) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 8191246162823429537812) (lf 974931) (lf 974931))) (node (node (lf 121506572230805) (lf 109955995041803) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028272) (lf 918836583665713204) (lf 175926223028272) (lf 175926223028272)) (node (lf 12691792317210304249880) (lf 6051207670890045292552) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986733119) (lf 6494019616045590200356) (lf 7986733119) (lf 7986733119)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 8781623053369664536624) (lf 10000375941)) (node (lf 3288653833) (lf 1008926169741606923) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614601) (lf 9150539925943575281722) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859779) (lf 8560289124092278980616) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1008918473160097816) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 1117019159478976612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960227) (lf 7453376395475658784780) (lf 16040960227) (lf 16040960227))) (node (node (lf 954848892909928580) (lf 102258473893899) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1008892085149630492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308436063486623812) (lf 1103500667773452336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1108019663920054450) (lf 6494001593950499291158) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375596055) (lf 100064618348598) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 954873077803057204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909840411) (lf 6125057697579801018376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 1044936279626416164) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3473723) (lf 972891881070067792) (lf 1122313)) (node (lf 102815948431523) (lf 837755296490422296) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560226109437932765320) (lf 981901273039798336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 774704901304713244) (lf 4362477615) (lf 4362477615)) (node (lf 14027448523) (lf 1103503963624030216) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 7969687075554907602964) (lf 7315693645) (lf 7315693645))) (node (node (lf 1261056275853262868) (lf 837755296490422283) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 954857684640202796) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564352199) (lf 1103503967784779846) (lf 14564352199) (lf 14564352199)) (node (lf 2040055) (lf 6493992588950267789338) (lf 2040055) (lf 2040055))) (node (node (lf 15033680028) (lf 102261292744715) (lf 15033680028) (lf 15033680028)) (node (lf 117111478853765) (lf 1035947767908483124) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 7674593206973476683784) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 936849888703545382) (lf 90117)) (node (lf 2617548835) (lf 1116994971498381370) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 126450683117620) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101304989) (lf 7305676339897124077576) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 1044957171689521246) (lf 79791760533807327459983364)) (node (lf 12550758563) (lf 1008892084880637976) (lf 12550758563) (lf 12550758563)) (node (lf 99739700883462732043010058) (lf 1035947767908483136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 7231799293808627335180) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957257) (lf 3539301) (lf 5435957257) (lf 5435957257)) (node (lf 4362477585) (lf 819740897712701468) (lf 4362477585) (lf 4362477585)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 828753600833699860) (lf 15906480301) (lf 15906480301))) (node (node (lf 85231410240267290920763402) (lf 981870486713761803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 1116987273641459756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577667271) (lf 1103512764549021776) (lf 16577667271) (lf 16577667271)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335429) (lf 3522841) (lf 7969786166841337839658) (lf 1335429)) (node (lf 3557138469) (lf 136348770959424) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 900819987743703094) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070927) (lf 999900281473581064) (lf 14967070927) (lf 14967070927))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 7969930296323065118788) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 4295393304) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1035937872303915080) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 7969732107153134878732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 7822257242551085383708) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 765696606900404250) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315529777) (lf 1044936278552674324) (lf 7315529777) (lf 7315529777))) (node (node (lf 15944730714125) (lf 1008900880973791243) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 9150566939844758159404) (lf 105015911309487) (lf 105015911309487)) (node (lf 1777753) (lf 6051198663690790535176) (lf 1777753) (lf 1777753)) (node (lf 2105589) (lf 7969930273233320935450) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 7969876242132420296752) (lf 4630585349)) (node (lf 127005338427555) (lf 1008918473160097803) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852041) (lf 954865381221597242) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709890961617) (lf 7969885227341442498568) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 139275) (lf 3342673) (lf 8560262142076933308496) (lf 139275)) (node (lf 8707709976289488486540) (lf 116553870213144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032805) (lf 8560081960708442816524) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 8043699236229295472668) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 1103496269055787046) (lf 14698586323) (lf 14698586323)) (node (lf 13651122103079349665842) (lf 8191291198819703324692) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14832345237) (lf 123151745187851) (lf 14832345237) (lf 14832345237)) (node (lf 5570617411) (lf 1035930175722176564) (lf 5570617411) (lf 5570617411)) (node (lf 14564368585) (lf 7231799291609604079624) (lf 14564368585) (lf 14564368585)) (node (lf 210014103650366) (lf 7010555471708161441828) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 1071961177267748926) (lf 13221798021)) (node (lf 7046733833) (lf 123152013983755) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035269) (lf 1116994970223149114) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162274341) (lf 6272559594774731063308) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695889) (lf 3539291) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1035944469373550616) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (node (lf 16040681643) (lf 8781559983183671934988) (lf 16040681643) (lf 16040681643))) (node (node (lf 10256632912558071889926) (lf 119856096296984) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16644513974) (lf 954857684640104492) (lf 16644513974) (lf 16644513974)) (node (lf 119311307530389) (lf 134704134553680) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 936849887629803542) (lf 958517) (lf 958517))) (node (node (lf 1826975) (lf 100064887078966) (lf 1826975) (lf 1826975)) (node (lf 55531042054213) (lf 981896874993221684) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610379350219) (lf 7305649318299359805448) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 8781541981979301953572) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3227925) (lf 1071957877524906022) (lf 155655)) (node (lf 3422904355) (lf 116553870213131) (lf 3422904355) (lf 3422904355)) (node (lf 12027628456416746422278) (lf 7379535399074901999670) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911))) (node (node (lf 109960827576454) (lf 3506497) (lf 7674737351848366751806) (lf 109960827576454)) (node (lf 26941055131661) (lf 94561490010136) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 126450683117632) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288167) (lf 6272586616372495335436) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187981) (lf 3457383) (lf 1187981) (lf 1187981)) (node (lf 97318457409680) (lf 918820090991247388) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 909359) (lf 7674611227969055965204) (lf 909359) (lf 909359))) (node (node (lf 102815008792731) (lf 1116978477548142603) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 9150485875051465343020) (lf 12685107373) (lf 12685107373)) (node (lf 14967005335) (lf 5460866824533992112136) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988130267224) (lf 7969786158045244817434) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1335431) (lf 3277083) (lf 855785096081817648) (lf 1335431)) (node (lf 55528894341157) (lf 954873077803057163) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 8043735279319965663286) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332690018385) (lf 7674701293364533772296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 3195211) (lf 8560262135479863541828) (lf 112709673787525)) (node (lf 103915460059277) (lf 6711312408) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 954875277900152908) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274597) (lf 7453232280287582666764) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 9150422815860589019164) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8265082710607389065360) (lf 1103478676735262756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1657385143260282928) (lf 7305793440084505690132) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1279038238836817932) (lf 1116987273641295883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192414) (lf 1116987273641754668) (lf 105015844192414) (lf 105015844192414)) (node (lf 66526426865737) (lf 7010429355525432049672) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 8781623041275036631066) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 8560181059691454447664) (lf 2483200005)) (node (lf 1035923583015338118) (lf 981901276059746388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485861384) (lf 1116994970222854202) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17248821457) (lf 8560199052099731406856) (lf 17248821457) (lf 17248821457))) (node (node (lf 90119) (lf 3473749) (lf 90119) (lf 90119)) (node (lf 3288719403) (lf 136347495432216) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 1035944469373681748) (lf 130306155323589) (lf 130306155323589)) (node (lf 860233) (lf 936849886958714892) (lf 860233) (lf 860233))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 8265096193911231774748) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 134702523875376) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 8560262109091584475156) (lf 2007219) (lf 2007219))) (node (node (lf 121506572181645) (lf 126450682724363) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 116553870213172) (lf 14161584323) (lf 14161584323)) (node (lf 16711885001) (lf 6493947543058389352456) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7674638258362913259556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3522869) (lf 972885284000301124) (lf 188423)) (node (lf 1400875) (lf 126450683117579) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 109957874253888) (lf 128106595131529) (lf 128106595131529)) (node (lf 107598678076771388835266596) (lf 7231790286609372577804) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1117012562409111576) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 130857723052202) (lf 8781623033578455236620) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12282159251) (lf 126452897726488) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1035922479140732972) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 1103496270666399806) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 7969849206241004863510) (lf 991351) (lf 991351))) (node (node (lf 12819095703) (lf 102263910039610) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 981901273039798324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245001371) (lf 8560027915313891016712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 7674737338654227218470) (lf 548875)) (node (lf 15235063971) (lf 123151745286155) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 837769592960401462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6376087631) (lf 7969786148149640167432) (lf 6376087631) (lf 6376087631))) (node (node (lf 221195) (lf 3195205) (lf 8560262132181328658494) (lf 221195)) (node (lf 59926672416781) (lf 918828887084204056) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698520779) (lf 9150503904843137646664) (lf 14698520779) (lf 14698520779)) (node (lf 127008828350631) (lf 7453178237092054122508) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456905) (lf 3441009) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 85768618278940) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 1103473178103300116) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 7674638249566820237332) (lf 7449976937) (lf 7449976937))) (node (node (lf 120409073885339) (lf 837764098019508268) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 16577716375) (lf 6493884492663606050824) (lf 16577716375) (lf 16577716375)) (node (lf 141303956054201) (lf 7674701303260138422298) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597579) (lf 3391773) (lf 972878686393663536) (lf 1597579)) (node (lf 11074289796) (lf 109960491728968) (lf 11074289796) (lf 11074289796)) (node (lf 57729259986953) (lf 981884781036519478) (lf 57729259986953) (lf 57729259986953)) (node (lf 193520556769360) (lf 7305793433487435923464) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 95118293049477) (lf 3391821) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 130304007577765) (lf 100059853537304) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 9150566957436944203852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7047274569) (lf 7010528436916257636364) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 981870486714056732) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229187940496) (lf 1103496268921569316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 8191237155624174780436) (lf 958547) (lf 958547))) (node (node (lf 12684861595) (lf 4295393291) (lf 12684861595) (lf 12684861595)) (node (lf 175926223028272) (lf 1008906378532012084) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287234073) (lf 7969660047360073564168) (lf 53332287234073) (lf 53332287234073)) (node (lf 1941693) (lf 7674593222366639472676) (lf 1941693) (lf 1941693)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 8560226095687728234544) (lf 10000343173)) (node (lf 3288653861) (lf 1035944469373550603) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 918836585276473402) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892579) (lf 8781587002582412951560) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3227993) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 109957874253848) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1117012562409193562) (lf 121509793800333) (lf 121509793800333)) (node (lf 16644907238) (lf 7969849200743446724620) (lf 16644907238) (lf 16644907238))) (node (node (lf 954848892909928580) (lf 94567060045848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 981870487385358364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1103492971191943216) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 6272631657866327261206) (lf 1859795) (lf 1859795))) (node (node (lf 4228112411) (lf 837769590141796359) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 126450682822708) (lf 15235342531) (lf 15235342531)) (node (lf 136904298930377) (lf 7674539163777948139528) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 3359035) (lf 1071965575314260038) (lf 1237127)) (node (lf 10994520702000933650442) (lf 1117019159478976523) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107668906121) (lf 1008918473160097856) (lf 128107668906121) (lf 128107668906121)) (node (lf 61029942616103) (lf 7969660049559096819724) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 126450683117592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989319) (lf 1103492968507588616) (lf 6375989319) (lf 6375989319)) (node (lf 893029) (lf 7010438369321756573716) (lf 893029) (lf 893029))) (node (node (lf 48929945346069) (lf 85770967089180) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814563866) (lf 7822257251347178405932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003002017000365523092) (lf 1103509465208782916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974903) (lf 7969930271034297679894) (lf 974903) (lf 974903))) (node (node (lf 15100780689) (lf 954865384644313146) (lf 15100780689) (lf 15100780689)) (node (lf 117111747289283) (lf 1117009263874179124) (lf 117111747289283) (lf 117111747289283)) (node (lf 999920078253801626) (lf 7010510420318724866056) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 7305703377987562766374) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126452897726528) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 981884780365217846) (lf 15503777987) (lf 15503777987)) (node (lf 123710025195727) (lf 882806691161735176) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1269899) (lf 3162439) (lf 8560181070686570725444) (lf 1269899)) (node (lf 11068532859376786292748) (lf 94564711235608) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8043708269824413548682) (lf 981894676641169480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 8781343810401557757964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 3539313) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 8043600157037493141532) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1103472078725873686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449944113) (lf 891813891221798932) (lf 7449944113) (lf 7449944113))) (node (node (lf 8043618172539944263818) (lf 918828887084204043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 8486457131592242069548) (lf 4362592303) (lf 4362592303)) (node (lf 1108007568621060246) (lf 7453115184498247565320) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 9445854497302812229816) (lf 8560172040397571784730) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 7969849220534656024624) (lf 7158066364012550996100)) (node (lf 6912532515) (lf 1117002666804314123) (lf 6912532515) (lf 6912532515)) (node (lf 57730333745221) (lf 1035927976699265078) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321433) (lf 8191237149027105013768) (lf 15101321433) (lf 15101321433))) (node (node (lf 6346382602072256233604) (lf 3539277) (lf 7969930299621600002122) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 954865381221548056) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 1117004865827799116) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032805) (lf 8781415867995595816972) (lf 8121032805) (lf 8121032805))) (node (node (lf 29139004465171) (lf 3441021) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 7822320292945868685340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933395) (lf 1103478676869480486) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 8560181044298291658772) (lf 974899) (lf 974899))) (node (node (lf 103914386186381) (lf 112155286732811) (lf 103914386186381) (lf 103914386186381)) (node (lf 21475369008) (lf 954865381221548084) (lf 21475369008) (lf 21475369008)) (node (lf 12691900403601361141784) (lf 6124994647185017716744) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 7449862207) (lf 828755800930730020) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 891817192172601406) (lf 11074117765)) (node (lf 7046832167) (lf 119853479051275) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906183) (lf 981886980059775034) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859747) (lf 5534689831825006821388) (lf 1859747) (lf 1859747))) (node (node (lf 1187979) (lf 3391835) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 112156897542168) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 1103458883646619656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960171) (lf 7674737324360576057356) (lf 16040960171) (lf 16040960171))) (node (node (lf 116558702747780) (lf 4295163915) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 1035913683048103964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063486623764) (lf 1103509463866605616) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 828753600967917590) (lf 2007157) (lf 2007157))) (node (node (lf 6375858207) (lf 900819990092513334) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1008916274136809524) (lf 1613893) (lf 1613893)) (node (lf 1558297154224275530) (lf 6272631650169745866760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 7674701308757696561188) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1677860873) (lf 3506491) (lf 1044949475108126800) (lf 1677860873)) (node (lf 11611234467) (lf 85766202163224) (lf 11611234467) (lf 11611234467)) (node (lf 8560262138234951729288) (lf 116554944118848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108203214782563847118798886) (lf 6051207673089068548108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 3375461) (lf 1140957193) (lf 1140957193)) (node (lf 4362477615) (lf 7822194192156302082076) (lf 4362477615) (lf 4362477615)) (node (lf 14027448519) (lf 1103509461182251016) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 6125057704176870785044) (lf 7315693613) (lf 7315693613))) (node (node (lf 1261056275853246472) (lf 85766202163211) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911276699) (lf 981879282807078956) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564352151) (lf 1103509465343000646) (lf 14564352151) (lf 14564352151)) (node (lf 16712130743) (lf 828752501724708890) (lf 16712130743) (lf 16712130743))) (node (node (lf 123155906789520) (lf 102263910334522) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111747289221) (lf 1117012562409111604) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 7969741112153366380552) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 855785095410728998) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 972878685722574886) (lf 155653)) (node (lf 2885984291) (lf 109960223064128) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 136347495727156) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832804045) (lf 7674611221371986198536) (lf 14832804045) (lf 14832804045))) (node (node (lf 79174032212100) (lf 3408193) (lf 1071984267011932264) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 85768618082328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175202411205714526218) (lf 1117012562409111616) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777095) (lf 7453160222693544607756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3359079) (lf 5436219409) (lf 5436219409)) (node (lf 532529) (lf 837755296490618908) (lf 532529) (lf 532529)) (node (lf 16040714443) (lf 1103473177566429196) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 7674593213570546450452) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 1008892084880637963) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 7527172396562072010796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564253847) (lf 1103509466550960216) (lf 14564253847) (lf 14564253847)) (node (lf 13872496543863466164312) (lf 7674611231267590848538) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597573) (lf 3162395) (lf 972878685991010346) (lf 1597573)) (node (lf 6778363941) (lf 918844280247222283) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 1044936277747367944) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3342663) (lf 8191291225207982391364) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 109955995041816) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710733) (lf 1117002666804543560) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8043618171436002656284) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 909811794976522266) (lf 114912724066449) (lf 114912724066449)) (node (lf 7047094321) (lf 1071957876316946452) (lf 7047094321) (lf 7047094321))) (node (node (lf 1279038238836817932) (lf 94564711235595) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309471) (lf 1008900881242652716) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287332425) (lf 6124985639985762959368) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 8560226083593100328986) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7674737344151785357360) (lf 1409392645)) (node (lf 127005875298467) (lf 112156897542155) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 981886979388473402) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041))) (node (node (lf 139271) (lf 3375445) (lf 8781623070961850581072) (lf 139271)) (node (lf 8707709974640019669132) (lf 119852807749656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1008922871475208276) (lf 121509793849485) (lf 121509793849485)) (node (lf 7047258185) (lf 882806691430170636) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 918820092602056732) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1103509463195516966) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 8560226080294565445652) (lf 2023669) (lf 2023669))) (node (node (lf 12684861581) (lf 123154631229492) (lf 12684861581) (lf 12684861581)) (node (lf 6644359235) (lf 1116994970222805044) (lf 6644359235) (lf 6644359235)) (node (lf 16711885013) (lf 7305586267904576503816) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 7231916400593078714404) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 891820490707484740) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 1035951066443415563) (lf 7046832137) (lf 7046832137)) (node (lf 114912455598217) (lf 9150620990736868098106) (lf 114912455598217) (lf 114912455598217)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302667) (lf 3162463) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1117009263874179096) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 15235375275) (lf 7969930265536739541004) (lf 15235375275) (lf 15235375275))) (node (node (lf 10256632915856673923078) (lf 123154362794008) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16644513974) (lf 981879282806980652) (lf 16644513974) (lf 16644513974)) (node (lf 117112149942421) (lf 134704671424600) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 972878684648833046) (lf 2040053) (lf 2040053))) (node (node (lf 10671579287) (lf 1035927978913873974) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1008918473160097844) (lf 55531042086981) (lf 55531042086981)) (node (lf 121510733373595) (lf 7453223270889304653832) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7969930278730879074340) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 8560145025396877279270) (lf 548871)) (node (lf 11208532131) (lf 119852807749639) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 7527109351664846848054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338139) (lf 7305703361494888349704) (lf 6510338139) (lf 6510338139))) (node (node (lf 109960827576452) (lf 3522881) (lf 7969903271426765963326) (lf 109960827576452)) (node (lf 24741897609229) (lf 837764092583575576) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 136347495727168) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 828747003226963980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 954848888547082268) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 1103490769752735756) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7969759133148945661972) (lf 16040911055) (lf 16040911055))) (node (node (lf 120407194837147) (lf 94561490010123) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 7822338316140471222316) (lf 12685107357) (lf 12685107357)) (node (lf 14161600663) (lf 6051162634893771505672) (lf 14161600663) (lf 14161600663)) (node (lf 136905775456441) (lf 909828290133966874) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597575) (lf 3293467) (lf 882806693846089776) (lf 1597575)) (node (lf 94569074278532) (lf 981894678989979720) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 954863183272247350) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457315920) (lf 7969849198544423469064) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293082253) (lf 3244363) (lf 8781623064364780814404) (lf 95118293082253)) (node (lf 130303739125901) (lf 126450682724376) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386436) (lf 9150539935839179931724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500755045) (lf 8560036924712169029644) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 900805692213428252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 941365585509941392) (lf 134702523777060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1657385142991847472) (lf 7453367392674450538516) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 156132597465100) (lf 1116987274916986924) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015844126878) (lf 837769590141796404) (lf 105015844126878) (lf 105015844126878)) (node (lf 48933972287513) (lf 7231790284410349322248) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007261) (lf 6494001601647080685604) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 8781541988576371720240) (lf 4630683653)) (node (lf 1035927981061849222) (lf 981901273039798283) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 7527172404258653405242) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005191888) (lf 7969930263337716285448) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 253963) (lf 3490133) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 918844280247222296) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 1117009263874310228) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 972878683977744396) (lf 8121032777) (lf 8121032777))) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 954848889621086236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 1103486374122078256) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 8781623037976501747732) (lf 2023651) (lf 2023651))) (node (node (lf 8117414155484147122316) (lf 136348502523956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 119852807749684) (lf 15235326147) (lf 15235326147)) (node (lf 123709622493385) (lf 7231817306008113594376) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3359031) (lf 936857586492899398) (lf 319495)) (node (lf 90067113590792198824411146) (lf 136347495727115) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668971721) (lf 1117002666804314176) (lf 128107668971721) (lf 128107668971721)) (node (lf 107598678076773038304034852) (lf 7305577262904345001996) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 123152013983768) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1103486371437723656) (lf 5302214727) (lf 5302214727)) (node (lf 129757540335786) (lf 6051207677487115059220) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12282224791) (lf 126450682494987) (lf 12282224791) (lf 12282224791)) (node (lf 34638576050203) (lf 1116987273641361452) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406084) (lf 1103490773510832196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 7453367393773962166294) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 900822189115768890) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 1008922871206674484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 120410684874907) (lf 8781388844198808289288) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 7969885243834116915238) (lf 286739)) (node (lf 11476983971) (lf 9060515904) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 8486340043499488362550) (lf 13893181639) (lf 13893181639)) (node (lf 6376087583) (lf 8560081958509419560968) (lf 6376087583) (lf 6376087583))) (node (node (lf 352267) (lf 3227973) (lf 7674737355146901635140) (lf 352267)) (node (lf 59926403915789) (lf 954857684640038936) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 8265096218100487585864) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941383) (lf 7674539165976971395084) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 3457393) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1035913683047710748) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 1103478675661520916) (lf 5436448785) (lf 5436448785)) (node (lf 7449976913) (lf 7969786154746709934100) (lf 7449976913) (lf 7449976913))) (node (node (lf 120409073901723) (lf 94562295316491) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 8043735273822407524396) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577519767) (lf 828739306377019400) (lf 16577519767) (lf 16577519767)) (node (lf 136904835801273) (lf 7969849208440028119066) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3440925) (lf 1044936280431722544) (lf 1335443)) (node (lf 94569074278532) (lf 1035937874518523976) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 9150566945342316298294) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025212113) (lf 7453367386077380771848) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112710479093893) (lf 3440973) (lf 8560226107782356140102) (lf 112710479093893)) (node (lf 103915728511117) (lf 981884780365135896) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 1008918473428697164) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 860263) (lf 7453250294686092181516) (lf 860263) (lf 860263))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 85768618377244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 1103500666968145956) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7674737328758622568468) (lf 958515) (lf 958515))) (node (node (lf 14832345243) (lf 9328656436) (lf 14832345243) (lf 14832345243)) (node (lf 21475369022) (lf 100062269456436) (lf 21475369022) (lf 21475369022)) (node (lf 66526963769369) (lf 8191020976244990836744) (lf 66526963769369) (lf 66526963769369)) (node (lf 1810621) (lf 7969741127546529169444) (lf 1810621) (lf 1810621)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 8191327243009885143088) (lf 11074084997)) (node (lf 2617548809) (lf 1117009264881107028) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013063) (lf 8043735281518988918842) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007363) (lf 8191327221019652587528) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3277145) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1117002666804314136) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1035951066443448416) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638249672) (lf 7453367388276404027404) (lf 15638249672) (lf 15638249672))) (node (node (lf 116558702747794) (lf 94560952975371) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 8486484144393913319452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369429) (lf 1103496269726875696) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 6375596059) (lf 837769595309211702) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 136347495432244) (lf 14161633475) (lf 14161633475)) (node (lf 1117015867454554312) (lf 7969687068957837836296) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 936849888569327652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1368199) (lf 3391803) (lf 936859785516154954) (lf 1368199)) (node (lf 102816082665643) (lf 774704900767711256) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443769540) (lf 112156897542208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 136347495727128) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1103496267042521096) (lf 7449731143) (lf 7449731143)) (node (lf 893005) (lf 7969669061156398088212) (lf 893005) (lf 893005))) (node (node (lf 48929945346057) (lf 85765396856843) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414162721943142426) (lf 8043618180232095678508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003002018649834291348) (lf 1103512763743715396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798647) (lf 8191291199919214952470) (lf 7986798647) (lf 7986798647))) (node (node (lf 10604478608) (lf 954865381221548043) (lf 10604478608) (lf 10604478608)) (node (lf 117111747322053) (lf 1008926169741606964) (lf 117111747322053) (lf 117111747322053)) (node (lf 990912328639266970) (lf 7231871349203642138632) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7674638259462424887334) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 8560262118987189125158) (lf 1106053)) (node (lf 15235113123) (lf 126450682822667) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 100062269538358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025195679) (lf 891813890416492552) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1400971) (lf 3211591) (lf 7674755369545411149892) (lf 1400971)) (node (lf 11068532857727317475340) (lf 1116987273641295896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 9150566955237920948296) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 6125057699778824273932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 819740900799725596) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 1103478675795738646) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449747505) (lf 909828289731313684) (lf 7449747505) (lf 7449747505))) (node (node (lf 8043618171440365453450) (lf 954857684640038923) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592287) (lf 9150539918246993887276) (lf 4362592287) (lf 4362592287)) (node (lf 1108004269683425430) (lf 7674476113383164837896) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9187586568371679461560) (lf 7969885237237047148570) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 872488965) (lf 3211559) (lf 8560145030894435418160) (lf 872488965)) (node (lf 6912663591) (lf 1117002668079775816) (lf 6912663591) (lf 6912663591)) (node (lf 48933166948361) (lf 1116992771199893558) (lf 48933166948361) (lf 48933166948361)) (node (lf 141302345490641) (lf 8560172030501967134728) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7526974222789667537028) (lf 3178833) (lf 8560226109981379395658) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 102261292744728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 9150621000632472748108) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258185) (lf 828759097855049740) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 900805694092541980) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586627) (lf 134702523793446) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091))) (node (node (lf 121506572230797) (lf 116553870114827) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 981886979388424244) (lf 4765294659) (lf 4765294659)) (node (lf 12691900407449987383320) (lf 6493929528659879837704) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 210014640652382) (lf 7010528450110397169700) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 936853188446388286) (lf 13221601413)) (node (lf 7046750217) (lf 119856096378970) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 9150566947541339553850) (lf 119310502125705) (lf 119310502125705)) (node (lf 59930162520101) (lf 5682263784414951669772) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 981901273039798296) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 1103463281693196296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906463915) (lf 7969903243938975268876) (lf 15906463915) (lf 15906463915))) (node (node (lf 1237015) (lf 109960223064088) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1116978477548732444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308434414017740820) (lf 1103512762401538096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 6494019608349008805910) (lf 991349) (lf 991349))) (node (node (lf 1302683) (lf 954863185621057590) (lf 1302683) (lf 1302683)) (node (lf 46734412128323) (lf 109957874253876) (lf 46734412128323) (lf 46734412128323)) (node (lf 1558297154224275482) (lf 6493992579054663139336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 7969849213937586257956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 1071971072872398928) (lf 40133852274697)) (node (lf 12550774955) (lf 900805692213133336) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 1117009263874179136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407277777123) (lf 6272568601973985820684) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 4362477613) (lf 8043555121041219354652) (lf 4362477613) (lf 4362477613)) (node (lf 14966989007) (lf 1103512759717183496) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 6493992585651732906004) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269787) (lf 918820090991050763) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1008900880973955116) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054535) (lf 1103512763877933126) (lf 14967054535) (lf 14967054535)) (node (lf 2023655) (lf 7453223280784909303834) (lf 2023655) (lf 2023655))) (node (node (lf 15033680016) (lf 1035930175722176523) (lf 15033680016) (lf 15033680016)) (node (lf 954875284611965122) (lf 123152013983796) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853149) (lf 8191102041038283653128) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 882806693175001126) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 999900283486847014) (lf 286725)) (node (lf 2886000675) (lf 109955995140107) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965060) (lf 1117019159478976564) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832803997) (lf 828759097586614280) (lf 14832803997) (lf 14832803997))) (node (node (lf 900799099506311300) (lf 3440961) (lf 7674728344649111994430) (lf 900799099506311300)) (node (lf 1417261) (lf 1035913683047514136) (lf 1417261) (lf 1417261)) (node (lf 12175256455500821782538) (lf 123152013983808) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407277777063) (lf 7674521151578461880332) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10035389090457605734408) (lf 3408231) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318457409680) (lf 85766202359836) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 765688910319009804) (lf 14966972615) (lf 14966972615)) (node (lf 909415) (lf 7969741118750436147220) (lf 909415) (lf 909415))) (node (node (lf 85232590957988797898440714) (lf 85768618082315) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 846779546229620890) (lf 7822320301741961707564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577667223) (lf 1103512765085892696) (lf 16577667223) (lf 16577667223)) (node (lf 1693419988264583272) (lf 7453277323980437848090) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1138823) (lf 3195163) (lf 7969849217236121141290) (lf 1138823)) (node (lf 3557072901) (lf 918844284475113544) (lf 3557072901) (lf 3557072901)) (node (lf 40136939708425) (lf 918834386253217846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1008928926708908190) (lf 1071957875511640072) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000834017446539126980612) (lf 3424585) (lf 8560226106682844512324) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 116553870114840) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 9150620998433449492552) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 6494001588452941152268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 837755299309240348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 936833392740794394) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479568) (lf 7674701299961603538964) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 156132597514260) (lf 94567328940076) (lf 156132597514260) (lf 156132597514260)) (node (lf 860289795624386718) (lf 9150593961442522431532) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526963769429) (lf 6493920521460625080328) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 8781587012478017601562) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483134469) (lf 3408169) (lf 7969885249331675054128) (lf 2483134469)) (node (lf 127005875364007) (lf 1035940071326973963) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 102261292793914) (lf 57730333745161) (lf 57730333745161)) (node (lf 15101272273) (lf 8781541966586139164680) (lf 15101272273) (lf 15101272273))) (node (node (lf 253969) (lf 3391829) (lf 8560289163674697580624) (lf 253969)) (node (lf 8707709976289488437388) (lf 123151745286168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 8486511196778003169364) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032777) (lf 891813890684928012) (lf 8121032777) (lf 8121032777))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 9150503880653881835548) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1103478677137915946) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8781587009179482718228) (lf 2007267) (lf 2007267))) (node (node (lf 14832345229) (lf 6711312395) (lf 14832345229) (lf 14832345229)) (node (lf 13356277955) (lf 109955995140148) (lf 13356277955) (lf 13356277955)) (node (lf 15101272265) (lf 7674521149379438624776) (lf 15101272265) (lf 15101272265)) (node (lf 17249009888) (lf 7305703376888051138596) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 1105927) (lf 3473717) (lf 909834889216999492) (lf 1105927)) (node (lf 1333122667527847972) (lf 1117015861950873696) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128107668906181) (lf 954873077803057216) (lf 128107668906181) (lf 128107668906181)) (node (lf 107598678076773038304280612) (lf 828743704692031500) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433739) (lf 3211615) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 1008926169741606936) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 1103475376321282056) (lf 5436465223) (lf 5436465223)) (node (lf 130857723248842) (lf 8191327223218675843084) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10256632915856606773254) (lf 9060515864) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644513974) (lf 1008900880973856812) (lf 16644513974) (lf 16644513974)) (node (lf 121510599237781) (lf 134705745166440) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 1044936278686892054) (lf 2007253) (lf 2007253))) (node (node (lf 12819095707) (lf 1116992771199516683) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 112156897542196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245066955) (lf 7674584199774221926408) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 8560226089090658467876) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 7674728331454972461094) (lf 155659)) (node (lf 11476967587) (lf 119852807749643) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 7822257256844736544822) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510338127) (lf 7453277314084833198088) (lf 6510338127) (lf 6510338127))) (node (node (lf 1138699) (lf 3547567) (lf 7969930293024530235454) (lf 1138699)) (node (lf 26941055082509) (lf 94562295316504) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 7822338331533634011208) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 7010456379322219577356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 3375473) (lf 14026940557) (lf 14026940557)) (node (lf 11879694480) (lf 981870486713958428) (lf 11879694480) (lf 11879694480)) (node (lf 53331750395977) (lf 1103512759985618956) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 828759098391920660) (lf 16040911023) (lf 16040911023))) (node (node (lf 102814874558611) (lf 819749693805658123) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 8265060173910305767468) (lf 12684992669) (lf 12684992669)) (node (lf 16577716423) (lf 6124949611188743929864) (lf 16577716423) (lf 16577716423)) (node (lf 141303956185305) (lf 936849887898239002) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1204363) (lf 3326235) (lf 891813893100847152) (lf 1204363)) (node (lf 11544076450) (lf 109960223293512) (lf 11544076450) (lf 11544076450)) (node (lf 57730333745223) (lf 9150539923744552026166) (lf 57730333745223) (lf 57730333745223)) (node (lf 193520556818520) (lf 8560145008904202862600) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 112710479126669) (lf 3342667) (lf 8560289157077627813956) (lf 112710479126669)) (node (lf 103915728511141) (lf 136347495333912) (lf 103915728511141) (lf 103915728511141)) (node (lf 12248998395249496195084) (lf 8265123241897275113548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047274597) (lf 6494019602851450667020) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 918820090991345692) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229322190992) (lf 1103489671851704356) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657384043480219696) (lf 7674728321559367811092) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10537361557) (lf 100064618266676) (lf 10537361557) (lf 10537361557)) (node (lf 105015575691422) (lf 954863182198259764) (lf 105015575691422) (lf 105015575691422)) (node (lf 66526426865689) (lf 7305577260705321746440) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007229) (lf 828753601907441700) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 7969903263730184568880) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1008922871206674443) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 900822186766958650) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859683) (lf 8191291192222633558024) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3539285) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 954873077803057176) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 1008926170010091610) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915977) (lf 1071957875780075532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 8486457122796149047324) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 7969687076654419230742) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 136347495333899) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 123151745286196) (lf 13624729795) (lf 13624729795)) (node (lf 136904298930389) (lf 7305604282303086018568) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 8191147092427720228900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 3408183) (lf 972886383511928902) (lf 581639)) (node (lf 10994466657705893576714) (lf 136348770959460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311039013001) (lf 954875276826345536) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1035951066443415576) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 130857051963562) (lf 6124994653782087483412) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 819742003734659206) (lf 136348502523928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814629418) (lf 8043600165833586163756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002018649834406036) (lf 1103496271069052996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966841503) (lf 900822184887795723) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 116554944118836) (lf 112713432342723) (lf 112713432342723)) (node (lf 999920078253867210) (lf 6494001586253917896712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 8191246172719034187814) (lf 548883)) (node (lf 12013854883) (lf 6711410699) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 9150422830154240180278) (lf 15503794375) (lf 15503794375)) (node (lf 12913153249393756454942) (lf 8781442887394336833544) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 614411) (lf 3260741) (lf 7969885260326791331908) (lf 614411)) (node (lf 11068532859376786292772) (lf 981879282806915096) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698537163) (lf 954873078876897352) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941351) (lf 7969687071156861091852) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 1116978477548339228) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 134702523645972) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 8781442893991406600212) (lf 7449976881) (lf 7449976881))) (node (node (lf 6862900449933387776138) (lf 94567328645164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 8265096202707324796972) (lf 4362592315) (lf 4362592315)) (node (lf 1108007568621060294) (lf 7231754255613330292744) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9445854497302812360920) (lf 8781505947684724785178) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597587) (lf 3473693) (lf 1071957878195994672) (lf 1597587)) (node (lf 11544076420) (lf 1035937872303685643) (lf 11544076420) (lf 11544076420)) (node (lf 57729796874309) (lf 1008906378800791606) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101321437) (lf 7674728314962298044424) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552835717) (lf 3457357) (lf 8191327255104513048646) (lf 112711552835717)) (node (lf 130304007577741) (lf 100062269456408) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032807) (lf 7969759128750899150860) (lf 8121032807) (lf 8121032807))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 1035913683047809052) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 1103509463061299236) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7969885233938512265236) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 109960223064116) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1116992771199516724) (lf 175926223028272) (lf 175926223028272)) (node (lf 66526426767385) (lf 8559955857719852957704) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153055660864929980) (lf 8560036937906308562980) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 8560262124484747264048) (lf 13221568645)) (node (lf 7046750245) (lf 1117009263874179083) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035271) (lf 954865382295502906) (lf 128107132035271) (lf 128107132035271)) (node (lf 15504007331) (lf 8560262102494514708488) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 3342681) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 954875276826345496) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 1117015860944076896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16644907208) (lf 7969876222341210996748) (lf 16644907208) (lf 16644907208))) (node (node (lf 116558232961156) (lf 100064618266648) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 972874284387729456) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7674584207470803320854) (lf 1728691) (lf 1728691))) (node (node (lf 4228112407) (lf 837769590141796363) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 918844280247222324) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3440955) (lf 1044946176573243466) (lf 1630343)) (node (lf 11745468587) (lf 85765396856856) (lf 11745468587) (lf 11745468587)) (node (lf 7969930299079227113608) (lf 1117004865827602496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61029808136231) (lf 8559955859918876213260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719405) (lf 1117019159478976536) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 1103500665089097736) (lf 7449862223) (lf 7449862223)) (node (lf 892973) (lf 828747003763834900) (lf 892973) (lf 892973))) (node (node (lf 48929945329673) (lf 819740897712504843) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559963) (lf 837764095402262572) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967054547) (lf 1103496271203270726) (lf 14967054547) (lf 14967054547)) (node (lf 16712130791) (lf 8781623039076013375510) (lf 16712130791) (lf 16712130791))) (node (node (lf 123155906789520) (lf 981886979388424203) (lf 123155906789520) (lf 123155906789520)) (node (lf 112713432342661) (lf 119853479051316) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305051) (lf 7305658325498614562824) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7969786164642314584102) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 828759099868315690) (lf 1138821)) (node (lf 1351717) (lf 136348502523968) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1035927976698970166) (lf 1646665) (lf 1646665)) (node (lf 15101321423) (lf 936849886690279432) (lf 15101321423) (lf 15101321423))) (node (node (lf 1663115) (lf 3227975) (lf 7969903274725300846660) (lf 1663115)) (node (lf 11068532859376786243596) (lf 100059182432280) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921925) (lf 1008916274405441608) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 6272631652368769122316) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9150404801462079504412) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 134702523662358) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726417) (lf 936849887495585812) (lf 7315726417) (lf 7315726417))) (node (node (lf 8043618172539877081226) (lf 981879282806915083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 8265123224305089069100) (lf 4228341815) (lf 4228341815)) (node (lf 1108007568620961942) (lf 8559919828922833928200) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445854496202495295672) (lf 7674755346455666966554) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 954875276826345483) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 900822184887844922) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101321425) (lf 8781532959386884407304) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 8781623067663315697738) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1035930175722176536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793849541) (lf 981901273710936148) (lf 121509793849541) (lf 121509793849541)) (node (lf 860261) (lf 7453277316283856453644) (lf 860261) (lf 860261))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 9150485866255372320796) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586579) (lf 1103489671985922086) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 7969903248337021779988) (lf 811059) (lf 811059))) (node (node (lf 10537312397) (lf 119852807651339) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 1008908577555300404) (lf 5033730115) (lf 5033730115)) (node (lf 103972048137830297449857048) (lf 828744803935240200) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 210014640652350) (lf 7969759141945038684196) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 972881985465417790) (lf 11074183301)) (node (lf 3288637449) (lf 1035947767908483083) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147913) (lf 1008908577824047162) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930430971941) (lf 6051198665889813790732) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1302673) (lf 3473755) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1008922871206674456) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 1103464381204840456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040878283) (lf 8191264172823892541452) (lf 16040878283) (lf 16040878283))) (node (node (lf 84022336846697872777953286) (lf 116557292929048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515702) (lf 837764092583641132) (lf 1515702) (lf 1515702)) (node (lf 12544308436063486509076) (lf 134703329247300) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958565) (lf 7674638250666331865110) (lf 958565) (lf 958565))) (node (node (lf 1302679) (lf 981884780365135883) (lf 1302679) (lf 1302679)) (node (lf 46734412161093) (lf 1035937872303685684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1558297154224209946) (lf 828752500516749320) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899086345) (lf 3309887) (lf 1044953873154637912) (lf 4899086345)) (node (lf 11745452195) (lf 954848888546885656) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443753096) (lf 1008926169741606976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608643271) (lf 6493929530858903093260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (node (lf 401453) (lf 774704904525938716) (lf 401453) (lf 401453)) (node (lf 16040730831) (lf 666609718516678668) (lf 16040730831) (lf 16040730831)) (node (lf 1941709) (lf 7674584206371291693076) (lf 1941709) (lf 1941709))) (node (node (lf 50031738724379) (lf 954848891969896476) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 94564711399468) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577716441) (lf 1103500669920936016) (lf 16577716441) (lf 16577716441)) (node (lf 16577781943) (lf 828753601236353050) (lf 16577781943) (lf 16577781943))) (node (node (lf 15033663632) (lf 1116994971229945914) (lf 15033663632) (lf 15033663632)) (node (lf 7822338331541218279556) (lf 1035951066443415604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 891813892429758502) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p38003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220445251dfa3be0362927c05b055208b6107822ca49b1fec06c51c186da03648e08182a49748ac1dd5249821a0c1a923c20d2391491603480fb0146020c921c7e70fe109b61b6826ca35301d48d4524183ce46f291fc09504d948563ae9214a47b0bf41dd523b872e0eca91cc73b0f8121d649c8874a46f017c11951c580be4712903c071240d489e0869226a46b1e541b45233918622043fb47f590a623ac3fa5231822e48be170830ea3cb026408682b123c948b602a911aa457249c4435229872e46fa913c2b1061548961708248a4471e1c910c7a1124a24e449b521f90ce212e48b884aa43b01c402991a2a43701cc092921983be05ba90bc4170b411e263ae85370b5e1e228d4c2e1235148563b58786a42700d40108232a423251c46dc93911b5483e22b852ca4170c6c905520d862e482e4398370a2f70c141d94873a2f621ca8c4d1890bb9249e49489269003200406c48c79272231a904c763062e0caa903c113010948161d99181a30221ca901c317065148060f383b0a3ff1ab487351fd86360e7c1b851ab821646aa404c80912661f928fdc4ff01ed47e62858626a3bb04248ee51bf8ec646fa11bc07303d608da8f9c021234546fe18b91f2909f09bc06c91bf109d2136498884ca3ef18e42ce51f5840e19dc11f483f924220fa3f3c9210fcd058603581608f9f01ac3e751f3865245d41b851f1928a21ca8f7c1190c8e07f28f6c05300091fbe49987eea3d71f843e051e98eba1f848c951e7a1ae23ea8f2c05b0175478e41e91e19266213a8efc7f912621fb28eec09900a202ea8edc05100a607323ebc8a501b21f5c40151d98ffa03628ebc0d9081a1ff48eac921113d210e42188eb1145474e1e08412a21f0154887408580a602128e8c09f239f13e407b51cda39a036240ac921102947363ff914102bd1f3e06c87fd0f9e20540b351cb841a45fa8d5c099037e46aa408c931102146ee03591baa35b03648d687e2a3930bb403a8343049120ae486882aa38f016c8e2c20d0465209e4998826913724c444d51c381b21ff43e7889f0815470641391bf92661fea8dec2e30759066e04d819aa377048c8dcc0d90ffa1f3c40a8160a36f042404251b5824a05ba40bc817121a21028d9c81112621f8a8d8c933101146be22c85968fa71f4c4214237868a05ba117c22f004608da0cfc09b025a067a8d6c9310ff146ae02c80baa353083412451a78ad2055a8d2c94b122b1ca43eec7dd122943de02b90f692871efc3f0c9430fc224d649a87a0a347044404250dd8136067a1d5c76b21b90ea61d580f1075146863b383f50c0a15b28bad17510e5467e3b385c50f35467610b82190eb11f7e3b285d10d9e1e5a3c4c55b119a1e243ef892ca33702bc270519987b613828cbc17f034d465649187e11286464e3b587c0a323145c316518f924a218e49c8862a31b0bd41d9518b875a03840fe51898e721f028c3c8f50fbe222c1da518587260ed28c1d131007546063f08882a2ff016c118517d8ee61f028bdc7e111060ed2436c883128a21b28bcc62d10cb231c49c88f08fb721941da87db110d45de4a19175928a21828acc32b22671e8489988648fb31f6449b9158a2e71d743c4491f923e1d0a8b8c835119324a446448d991b2251441848218fbe20828b7c05f046145b647088f710f545ae4629169928a23628b3c7db10e20cea8b2c83522c724a443247c985d20a1229fc5370a7e0f9c00d889112621f228b0c6ff0bf6124c26b515f8f7a1c9c8aec943128a243a299c62d124e24a447945298a52038c299515b8ee60e6419c51598dea1e828abc5910b1204da8aac071022602128a9c12902a144061e79100a2a304940a84cbda2a21aac35d8cbca2a332ec3588cb8a29f453c726842b1c851e7e3e2879ea29f4514728842f1c8145360a880350465452e1c58386a2931de43ce514781c603cc0fb5145888210a4722408780ee1df420e400580e2044404340018012001400084e70852102c0b09143914245064868816a27f1074344c67f0d121d6289ec1e30c4d44ee07480ef007544e637991378ebe19b489ac7a111fe44ce494893aa263084410987588b331df42cc80770a021072897c7790f2d44b63ca85d4a25701c408c846f010d44a6088912783be07d2892c50b01ed448e30084dca2431d343a9859aa23f1ddc3ce511d8c1a18c288dc111223301c40425117822201c4234808691cb24c44725115824a054a889c60109c107fe06e80eb03f507e60ff80df03f144465c1838b1895443e03884710111443631f910b89fa14c2884c07108d60222186c1170619441e08b830ea20b146c44d89311179440e1728710a203027c280849a8b3f167c3a78598a1ff192c32287b6a1fb18f431a87b6a1f7166c2cc877d21f543d604f83c921e943ee27d8077089a0f1c20e50f983c618fc27e8626a1ef01c408a8465010d43d625b84f9093543ce3d083b3126e24e444250f18e061d24877c609071e1eda876c6090f6d43ae3d088d9128a24d2874c2150509439e3ae87870cce439649288fd927223f2871c29721c31e8442d89171279437e3a487030c021eda86ec78721b71efc86cc92321af25144a150d5826a0662869c75d0ede1e222a3c5450a8e00ea868c6f706021cba867c31b072a0dba866c3010dee0a5a3c2c75d0f09432e2888517196d) (ReplayFast.packedGroup 6 0x4a62994c0f103e94c9e1719106a64b07840fa532385ae4762990c1170a594c7e31f81faa63b18143db531b86da0b54412884d26360054139531b86da074c0c15319875e4c5e18e8386a62b0b8c1874213842608ca945c2e303de4a2a892c1ef22494c4e38893118ca61bb2987c5c30a824682986c3bd08154c2e1e58402a5cf142c973512585e24492984c82503094c1e18b836ea60b12a4052530388d60012980c56908054bfe3f1881125914bf601c8232a5f70ca4431888507654be60b091410fa14bde27d852aa5eb1e5436b42bb85760ae43db41cb821e072c26780bca5e747c449a52f1878e0ffa977c03908014bb62ab8148a5d706840ac52e983420542973c2f10e214b960b0925703094b8e9368806a5c30744091835aa5bf0dac1d352dd86d6060a96dc50925b30f1c20e52d780aa446296ac33106bd4b4e1de840ca5a302f495a81faa59f43fc0fe52cd89a202fa965c701057d4b260e8812302c14b1e44687a08583142407b42bd85821ecc15e52c58de623da961c2f107594b061e3845108054afe37f87b6a57b043c26680bea5770f1c20152b98e020b0a959c34506bd4abe379928f8f424a3644683b487970f341e58758a50f016c15d84d5017d49ce0ea88a8a4df0bc41d7526d9022058292fc7e10f794976143822ea2a7017c8a9915106b949160299118a3eb23d431651d3823214aa8a7c8b9126d2106420914102cd4536092925ca29306fc95951458f020d521adc81502cd0d4e1a9875106b5210e421840ca27f048c0b3512f83b64aba29fc091250d14f629e853e928b01dc89f45998b32166a136c09504d925060819272927f0b64937493d80de47d249dc4ef23a524e6048924492671d948a449318d52453a494c05f2299248603b928e923f01dc946491d812249b248bc4432289020e03480828cd31d7c334466b8ebe19aa0c1c0930305029e04880a684df02541374185812606120c4c0930311103e037840e881b01bc20640a38122028a242c0970909102e037840a882701bc209441180de104211fc06d047d059e035816682c701ac0b1416580d605920afc06b02bd120e04b8482890f025c24340a581220292196c76306590cae3b1832a865f1d8c197455f8ec2157a2aec7610ab9156e3b0855a86531d8c1944273812a09ca244c09709111e1e3ae87868f171d743c545598ec21562138c09504e1061e04981868cdb1d7c33646658ebe1992333c75f0ccd24363b2912e810b01cc042490b9252247a484c9291211229e49488a690e324a443848499252212240fc929103d23fe49488fe91ef24e448e48b3927222ca42bc93910ad20ce49c88328f9b24843e648d39242234a405c921101522a6498925e911f24c4454488d911e223243ec88f10f921ae447886a90bf223c42f483b911e20ea411c88f104523d647b88f491c323dc47048cd91ee233245cc8f7117120e647b8838820f245c0834905922e242a45bc917116d240648b89008e8725143a148ed928a2412440c88111d9235e44088d69187220446148999102226246ac90d11a91f2e49987ca912724cc44947a192821e8249bc93f0f41247649b87a0900b24f43d047d592761e823a1c91d0e85041e402810680371f5400d47d18fa2006a3e6c7cd00351f2e3e5801a87430db40e982d50741489603a9224a4071d8c90147df8eee1f7a8cfc779233d1f2604e87c88f3f1d943cf511f8eca447a8a9c05f22a5443608c910c8937027c24d40bf813202fa124c0750491094603a8250849b01d4126424b80ea092a127c075049d0a1604e8284a1d3027487447978eca1e5a2b7c7670add107603b841c82df01cc0b7408b80e2022a05ec099017902ee04c80ba8183026406045758ece15d22b8c7670ae115b63b3856c8ae71d9c2b9408980e202223ccc7650f311e763b2879c8f371d943cd50d5813643520ccc09b0331065e04d8196833b026c0ce510f822a443a88bc057222d46d603991b4a56f196401d485b922e216a95ac4d121fd4ace08581f4a43301cc90c512f8b9644ba8f9c07303be47ca8dbc05100e646da958c70309ad4abe30987cea55b078c31d81f6a557159c0ad52a98c4e4a9e2a485f491d70464296487f91d621fa457c881115d20964988824a54b024407e828f008e028a951c2c525430434187529f806e101294ec09b03d24a2a94dc07503be0d1c0b7529983be03da8d1c039080923a603a805523451ffe20b859c81b303643ff890d11d2185a8aac05522a94a5e038805501114a563ff80d8a527014403891b6a523044c0158023251f117c044528d823613ec07b528b82364a2627e80f6a50f477c05351f3a3e605ba046c05701194a16172830e901b243440652838c761672940c0950f9d49fe44d87e2a4fb246c93dc88f111a0eea93cc82711391fee06c889f0ff522ae44e889f926622aa3fec09d05be03da3fcc0d90ff21ff449889210fc6227c0418009081549de086927580ea0b8407b52738872146a937c1d3012649ba938c11701ed49be09183350f9d49b601e80a6a4d7038c187526989ca01a41e0842d0819499e08580f6a4cb191c298480390060362931c0df24c303c4185525f8ff2036292ec05f02a1496e0348043087e020a92cc0df01e20c3a92bc8151051214e4758852a4ab03d4298489592422252929c20f058549460928236914b)) (q (ReplayFast.packedGroup 6 0x142c3884d278c52024c04b8091148e1bd428984b1117224dc6938d2509f2143e087852e895f50145398a370a1e04e425787c514ca3b5c52985a5271e23c446393870abd4e3ea028a73095e1f145328ed714a628dc2d285170c6546461e7841c9daf12bc3d38ed7268512be2878139146e024c04b8091271e29948c884af14a6181c2fc898914be4f64471883b0355464676b940514e64644529856d0e9e4e5636a8796a3234e3c532919113524ed476b8a37280a29cc3b285a50f6e1c0c523852914d60f8428890a2a3233b5c9cb9190a71f4e549c789a8a72b28dc9d09395280a29cc3b293a38e021eda9c7ca3727423b5c287813914d64d0c52983e3271d4e862ff84af14a54e562878139012202544e593a310ce218442d91f1272a26a437b93a0a747482419789fd04464f0a8c8d34314a53b5e2878139280a29cc3b28ed7274626a4381919114a615ac9d487c50f6e4e541c5887713fa4f844e553a99dae4644529850f0ad64e8c4d48703280a29cc3b293a90f6e4ed69ca838f10f6262441c9388a753299476b8a6b274626a41ed8a370f521af428b86f30ebe1c0c49b913911ee20e410f891127121cbc4c482f501720b1a8c8ced7274626a4381850f027228dc8c88a650b4a4f5c9d4849314bd4646257940514e61d943e291910f6d4e8e28783db027229ac9c7c9cb0df6024404a822b053a21648b188ff065a1cfc335509f812202549c74ed787b6024404b8a470dea12cc45dc8b71396101e3b1880487fb0ff401284068a1f3b5c51b93cb14a622ec53285a50122143c9d185171dca12dc294450f9dae28dc9e58a53117629942d280972752291c287852921753b5e51b93cb14a64e1c51b93cb14a622ec53285a5012e024484f8ed70a2e428c25e8528a76320143ee872ea753025c0488edd099a145c85d53a380ba130c1e483fea72f1d8404880950dee4e8c4025393862a21ac19448bb946e4f2c52984af280a29cc3b287c5272e1edc45d93a92323024c0489395071e4ed245dd40514e61f1451b93cb14a612bc3b28097012646449c18a5f272e1edc45d9393148d4ebe4668936a7271de42a4861926ca165c247848b083922ee049809701220f7c25988b1117647c441d9393035226229cbca372796294c2578097012646449c18a5f280a29cc3e286ff0c324d9432684f911d546469e58a53095e1d84470940514e61f148c886f1126d4e1e1f18a6aa323238c43e88df10b623849cb44af895e29949d786010bee180c46e8a4714be262446483df0a6e4e1c2ae44af8126025c04885a523224e0c9d88a5f131217ec523850f07be12bc45a88c9270e157a8c8c0970122237c45b919114be17ec523850f07be12ba8c8c8db11e216943069190a797024c04b80912812297c9f386050bfe291c532850f27b2237c45b93caa81b22dc259540b8c1a18baa04c5f90a8615baa02d405280f24949f7540594d61bcc3ae88f6a807231c47e86650e7a1562a00c5410b8215ba9cdc5430ae54e4e9c9939aa7ff27f49fec39706e54fee0488095276d4fe637a87d4a7ef1bd49c553f58f0216829f9c78106ad4fc62a08570a7df1dac9f6c6c90f0d4fae18a93e987320cea9f3c5410add4f962499364a7c721dc9f0d16324114f7e13e914aa727024c04a9392a7bb0e4c1c153db8bf6124c2f753d98c1a177a9ebc093012e4e0c29b93d591ba4f4e464855aa7a31dac8b953cf85d20eb29e6c51327971bd425853c986561cec8b953c783264eee2a485f0a72f4eac0488095272e1edc9dd9395812602541c59394a78b0e2c3db53c3871626a29e0d22b07694efe0f981f101ed4ef60488095071e4eee50e93b993524ede180829aa76b21ec4e5898910724ece0a281aaa75f024c04b85f70bfe4eba9d8c093012e181c2fe93af94be4e0c52953ad84fa1ba29d5c6f314d54ea637b89a8a74f23842f053a590761e829d1c9cb10b64e86111829ca73f24d418b91f106e94e763b189caa7370e344fe539984fa0e029cbc75b126d4e564fe939393964e4618b8374a717025c048938aa71f089414e538da44245ca9c5c51309614e26049809103514e1e0a289caa70b249c8b953838a6e1782900c2e906fa48029c0c09709e222a2933c09924cd4dfe2fd85f4a6fb017405e531f82324c7a9bdc7ef113938c67188e0905ba385a944c1e302324a229bcc06b1276450c0b3537790221fb29bac6530dcd38c616882cf1c614dce0218427081a49fe93f80829db33b8c33b8ed8a6e3014405e536f825a4862311c6230a9217ba9b6c1e5025a065a9b5c70309bd4da6089910980ae44220afc1d7066a057a9b3c401080a119c2fc856ea6cb15242fb86190bdd4d8e09381dd035e065a9b0c0ff009212a4053535f832e066c09a85eea6bb077c0fe535ba35606fc02c82b7056a07e40ad876721fd4d660bb8edca6af19243db535583c207f29a9c46f01154ade32d92b6a6a31a3c34a8758a69f181c3db534d87a60f443ac51c1812a0b548e0534b8c8e14a29a4c1c521fe0c3c18880f5017214ba9a3c4fb08394d1627e846f0a614d0e2a0856ca59b0adc966534185c60c32893c117224d4cfe22e8088a67b046c187533b88a2107299cc63f03f94cde01e843909524cd60419333a4860292998c1ed02dd4cbe0318404a65b1bfc376532b8042446298bc3ad075e0e3498b529980e6) (q (ReplayFast.packedGroup 6 0x5c47b1550381d603740fe49cb939623ba8fad1f50f81540638387bca3eb47d44a654ff873245f4a7ec3b329f722344a754f9847a25aaa7bc0ed01ba0c3aa7ac5fd0f6d53cea329208a9e301d40388df11fde097c7d754ef84b209547e054ed803a00ac11954eb81de037429854e988e6022aa73d11900460922a72c7e9114210b42058009010546ce8d98164a9c70c74a70c38b0705537e1de8423081553760ab815129b7181c2b654bd80a252f2a6cc5090839535e32986eea9ab1a34a1e54d381e6038c0fe54d18986533e1e4849aa99b04840d18184a9970b4407e91d88bd317a486e54c9a33a0922876c38d21d9531e2ec818883070b2c0c1513f83a244faa62c06b03b220021ebc54b07ae1d62a61c5eb22015306169823ea97f075c0b354bd82120222a5dd3c10f1552e6a5c94bb150a050c5a654bb827e051457054b995562c4c0a08beea96f01d4125803101ed236646c81a8a96b1504a59c7810eb152c635d9214a72b1dec9ca54678e721ceca3354af8a9217bc52985a0a95b07849de432d8de608a4196886710d2240446686670e7a156aa01c6f30b4a1af41f19402a957244439754a98926137aa53c805116e12d2a52c7810b2d528e01d85470ade05340fa54a18c1a176aa4fc38f0e0602e4161529f80424a7a14fc6fb044a0bf414f549d87320ed2988c09f013a4c42a4dc2f50e5151de3b19476a93337c47fe84271ffd525e47f8912a92b08f48045493882e1a8aa48c6bf14dd3ac61478eb0a91f0894336548d813e027437580e901ce027c04e9312a91714443934f6f8b96512a743c09f013617f42f94e839ede3a1c24f8e829edf12842518f6ea7974f2c31754898b92512aa43d0d70f7d521630484dca9071c143df43f587ea14c2a40c32b28ff21ac4979172a8bb026400f809d00625172a3ec90110cd51ee18a813f065551e618a832a8fff1df43ff54018bfe5002a3bd133240551d698986eaa8e3088ca3854738eba48849f65471844a2722a37c6bf0ccd51b62d4946b8a6e156aa34c09f013617e4a3154678ab60caca32c86b119d518e2a185f4a8c30c3c15e467d8cfa1d62a2fc8050fba1c9aa2ec2330589245648a8804a8b720144808664a8b3039c06d830ea8af007c01882328e5720143ee872aa8ab3ca40d18ed2a2cf459c4a454538dea24daa28c31722b1513e30685dca48700f404192431239513601780e502dd512e3bc879aa8931f7440254478a6e4f4e9e987d4a88b4ebc2ac544385ce0854125544180ba02fa14ac76310c623dc14a832e843b086c10e8758a87f236c478862ea87b0834125543b823614ba99dc3c7267550e633b8410a86f0994804543585b2076c8ec5433821a0a9405f543183ce0df40cb542f8ee21efaa16c1172857078407b5429822e509e0f180f6a84b0b7c185542389f614b2a10c20f0509507e37989a8a83b14dc2ee540580e65012a0dc4a1093e39aaa07d40f06cd506618090f2a82f1ca43ee892aa81f1de40f0940ea4ff49fc20554159ce605d472d54138dde1bfc24d540f83fa17243e2940ea8231f143bc85c9281f0d7c3cd540580ee167a9ffc119021639c29c0c03d0942029291fc5d90905060e14581828feb017c0ab44878fda028a0c1c0a30fea48fa0c0c1d10246060a006c4f105ae03fc25080a50fda21344478485090e003400c9381030209ca9e5c8f5126d4f0e08184e523214bb602692eca77b027417480f6a773440437f86e8a76b155c2dc4809887a155c4048082a757047c0918e5ca7530b8c1d74809901205229d0c4d10a5d46e609990dca32301ac8dc4ed780c608ca539c063007529ae32a877f0eb129961658205051209ba52fc0f501c6092c011808894a714048c84a478b82171c1ff42b7856e0c4608680be86130c440708308943b458c44349fd8e0e1ad439449cba1ae1ef24d4c6510ccd262647688fa92db23d44a644af8bfe15b21bac76b0f11056e093819682ab056c010815486e70dd441c809106e6262404981a886eb4eac1ba437386e626a4378837594d61d7c49b437393521bc44b68a650c060dd4257837314be024c04b8091117223849c18a530a8246842b68a4707b612ca4d4ca6b280a29cc379875f12da299430187c50eca1edc402885b277925b604b809306e6297c9ec916913961d8c53588bb8de624d21bac37314be501453983750b464f5c4b6814313950dd62e28a5286e729ac379875f143a024c04a837513fa0e5c3d0887d06e50dd653586f30ebe28740488095100a0dd442d93b886eb064ca028a730bfa0dd43b289a90f6e1f1453288bb0126024404a8ed7273b09f4745539785d20eba4d4ca6b0e0226a284fc5430ad926a63af86f121c226a4378909e86eb024c04a838f071a26a44e589fd062e0dd443c885b0dee4ef2693c5c5281122ee2fe940514e61d94049809511761edc6938a1d039a064c4fe938f872e21cc1b94a37910a45ea45dc6f1117628dc532938b0dfe291a51bc8bb146d4e1e3b088049f07173ca044a378de25014539809701221bfc5358a47096212cc28883e5146e294c2e9940891771bc445d4d278bfa50145398093012a1f145328a1d1f0626a405c8a470dea4e2c45891f11a4e064c9ff4f83943a024404a86f706020a6c42f939d0f413b5e2fe81b71a4f024c04b80951a4e124c37f85f50be63e0c3a986e705d6) (ReplayFast.packedGroup 6 0x28c701828705160c347064f3b8b4601dc039859f0c32540a795c04503460522723c02d003a17fcac04643883e1e542e795271b5d158e20f80ef01ba190c29885629b8717543028db78a8215ca2b1d0151b6e01dc03885631c3a386c2108e1e8ac736dc80a85631b5f01dc03886351c66390421b8e448c6b548471e84211ca1158e31a860b00e640546db8f2b2166190c20f80770f2a44b42b18f3a8c8740546db90b30c6a03b4075807700e601c4033901326ae190c6e18e331b8a36bc32391a703b239048a484e91b32012407f84a9220e3834166853f0e3a0a2c72386db1c05370e20f80711b86191ca9085c90dae38f26e1c647077a108427980ef01da03ac03880671e56370c0ec91491b3a441c7089553114a104c337955aaaa7024416680fd1005553e03b80750efa1a8a321c029003a190c2ff860302a63caa6e1c07300e2370c2108dc6aa4310acaaf4f2b80e23cac6d8535780e200a400e876702ae3372809d015216601d403890131b49469eac29356a1831df42d05015a02a469c21c8db72166107c03b94eb2a9d40568d3843f08724304859841f00ee4054a7590b4a5eb0a3c05351a7a18236dc859841f00ee4194a909095088a4bd484d50c1aa0610b42138db72a42430479748818c2e220440d50c1a02642ca79dc5a10f020d926dbd0b3005200748d395691b6e3cec860841f21665594219957301de0374aa9556580e203bc06e95649b6f3cec21690c1085601c46db9015aae642ca79dd0c1216601dca9090151e6a01dc0388daf088a3cecab9c7951e65405680a90b2aae31c1c33c556f8e0e0e64a17556d871a0662aaac86b065d43068609521883e42cca75c64729d54306859807700e243042b48da91e3610b478f50c1a166430480a8f1ea1835484038842d218154868598077202a3c6a860d5071b5142de3ab87510b4142ce31a860b280942663c3918f065535e603b957f1af210c4824c42d20f135e68378965888641b231ec431085a10cc8614635883e2594a8195212afa35e42168427086218f4ac190a90c6a428a31ec9652a065484abe8d792b0a18f2822c029003a55e280bc6fb04560cbc6b8d47d0cd918f620f8427086235c431e9017208935c6ab98d70a02f10c4213841f0f6e405c31f90a8a08b10c42198427085a107c8619575214535e64b295212afa35e403b8a67083e555280bc0ef01ba55b26bcd57d2a062594a90863f1af136b617a82591fe535e631e841f01de037403b90b71af210f42219099216655c4ac2956e8c7b03b403b8dad202e411431e933d2091411603b94f7208a110c823501781da10b421890170c7a4156a7b9050a02f41548604dad9b5a10b421886410c9643026d6c07700ea096480b863d1b5955f6a908965083e01dc038957d1262561caaa8e44ab0f01dc0388931083e561caaa8e56ab0f01dc0388931083e10a4aaa8e50a32b465490a5555aaaa541aac2c029003a07040a85583805a00742b595818c020ffaabfc07700e2387471084291c3d55f6a8195212af718fca025579871e0542abbc541095d55d6a939555aaaa544c3685573805a00743b38402aae300b400e84c90ad60ffaab7c7b72adb132c296556b9c92128c6ce556183260c741c1552192ca404ca81547fa8fe482280ac5692a0d404e2e095069e7309547ea4f33883e1b5a6dac605268536b603b8075202a54848094a6794ce110c22290b894cf42c422390b492cb36b4533807700e236bcab089649b5b299c03b80711b5e36b479a844300ee3ce431d8f369b5b01dc5338f390c7e552a533ca67083e36b4a75842d1b69259604089649b6b36d4a768efe9b6b01d412a8f049b5b107c5338427086210b4a008dad2a4e3cca6d6d4011b5a549c7974dad8c72549c7984a6780e2299ca8185c91b66108cab48dac94cf01c46da956114cd55962988db094cf01c4ab284231b5a55a44b285b714cd55a620f9567a802549aab2c071083e36cca8194010c7236c4a938f2aaac722848ea914123b2003c0b055618c52540aaafc4251c6d55763a9874d0b39556e33b87111ca555662f58626aaaf194433255558efa543aaa9c5311e891a96431832e8d431a943a686a0aaa318149f345338a661e2aaa7d06d2a9b109c834554b883e53aaa78d4ef29e155261588230aa8f1dac3de554589261b9aaa1c703017213823ebc7d7082555061e08482a37707448dd553f924a54f64318328aa7708a4901553984561bec336495192a24642a9bd52d1c3954d63ed9208aa6701dc0388e1d08563892a98c04301060fa444987e4a91f1beca47552f80e2386a795c0772a5e10b421c8f2aaa5f01dc0388daf084236b2a96c42d08724192a95c7e32a53226c205537ba6f60292a93c02d003a100a97dc31525f554964429523860a0eea9b9c3bd26e53fce03b807500e237dc7d8cfb104be3fcaa90c07700ea01c421484431bed547e03a80711bf23ecc12f8ff493b30c144ec551d84a60954709550d81de03ac03b80732a19546e1c9835caa33368c0b98db8aa2f09640bb8efcaa2b36f40b98da6aa271de4a87551180ea01cc03895111b7605dc777551180ea01c40ba81731b493d4603a807300e237640ba8f50aa1f01dc03985410b3954362ce85490c4d415699e9054aa17224c1f354f9a9f2255aa84c6530d452106420823eaa0f00a400e8156aa0b)))) (q (q (ReplayFast.packedGroup 6 0x4f1a98fc1e3263d4b3608792cc9243044c490491d81f624722f4c1e90bd1404e3409012a8df1714a8953fb8f8a52220e5c059039543a617390e8a717064c2f95343832617c43ab83869c1f170c9a14de5812602549c84a4f8a160bac07b4a319462379412c8fc89463094c12a8e0e90bf042c06044b18532217c2584969907606a242fc70112d2182c42f87630de2024c04b809114624fecac68805126a22dc8b4938b0966177c52783db07ca267c4ce85c12b0d28c63b186f121c125a63b186f10e0243844b444b189620a624b4c091012a265414e8a168963217c3b186f1012e02444b4880528de1d8c3788805149e1ec43d2850d0c9a170442f85110de2025c04888b70966561425887630faa249c51844b187ca12c2518ca512962295a4b4c85f0de222d69c588b7080d0a76115829c8963168c04b80910b8e28c428883df096222d4464855f028625a2ac6c7011349293e42f87b10de2025c04880950e02268c531822b053a216442a885d22c645a445c84b307b60f94527958b0ae604e4197558b8126025c29a85430bc22962ac4c20d049156162e985cf14620f94515546f916e12c24e1d0e10535217e42f86ff1489217e42f87011385217e3788095012208ac14e885f0ec61e824e1c6ff133526e618e8354935308a4a37429985321c0417f898c8fbf529490d42998f4a1bc414c89cf0e021bfc4e1898d138e26ec42c82250d7e23fc4d4866d06e60f841f289b90fbe26f24e1c6f101220254ac242998d921bc40498097012202543b587010dfe26344e389bb044a0a6442c885510be249c47f916912361e14a4786670e5e168c1ed83e50e7a144c2f089bd138626fcac3c543095d5616380898d138e089414c5583924e485293fc6af044a1bec4d447f985c2093a0a5c5570295000e3fc8003002649faaa8c125004200dc20195510801560619f824caaff0834126557d8eaa1a8aa09d4130dd155ee3ab8358aaf31f8c041440f877a103aabac10f018155ce28581ef0c4d530610394c0aad3017c0ac55678d761ac46305455a8aa3e52ab2c145154a16ac55746b38d7a1acc3638cd8994f10b44f949318d921ad4653463d8c7a24c2aafc113061d245e31e8e51122e395a533cbdd192e051459e463d8c7a299aaadc6cb0d923292aacc6f30cda554ea4b87288bd304d42f4537182124dc2aa5c5430be1056e0f4815aaa9303fc275853eaa671d641e5952f8cae00eaa93c3bf093e120aa82c68529b13ec609a85ed21b9133e7d88259099d53c618482df058953a608894e8a293077c8a454eb8a0655629abc12d046d4b8e37f865909221b9a8d3d1a715f208a457f51a784460894589512d804a0f24a6e50d9824a0d040b750b38efa1a7282ac27d057d405638387bf129221c448483390e7e19ea809c74d0e8e1d4c8ce8f3385c2092a6ccc05d0175292e21a84a9009203fc27383bd29be22748ea889311820f9c2d4851a92a347542054635822653a20ffc6f90cc906f65258951037a18d4213842d086607fc6cc9573214d36be30285728c6b292ca818647037a07fc6d78951149618d47994ff3836202f231ac41f00e21e54a7586349bff14dc2ac45638f7a43648b941ff8ac604e40ff94012a0537ae6ff8e1504a637aa7e3c1392801380e2f581989af31d243a285a0949706f46bc842d0862292c82a807504b240626bcd503037a380c211842900e23f1c6bc8e369f8f55eca814f3b877618cc723c8f51115380e03881bd01d603747018e3908423934abd81fc9c0703ac06e8e0303f9388e3a7875706b9380e20f8e470ac604e49f3952692a3158c03889511c06388c0b881731c41388e70181bd00e601c46df84311ec9380e2b1895100e206f420f80731c0636fc21694eb2a09380e2b1895102e2380c03881bd083e54bc21094eb1c3d380e03889510ac605c420f94eb1c3e54cca8195270b9e1b5a6bcc563083e04e4ab34951837a158c0398071003a00ac7018dbf023e366470f84e71af207644a88e071c4601140258d952a92377a711c0711c06107c2b18d991c3e06f42108e1b1e76204c8d8952700e201cc6df811f027203ac06e855302920684a0081f692a301c40398dbf00ea37c4166810512a135e670180711b32388c6bc4f3b9c0601c46cc8d790ac601cc6df811f1b6e388e711863b2a05380e0de842d00ea380c801825529da3f52701ce0329da53c2701c0ed2679373e08f81609b6f07640b044d3a8120ffa0dec1bd29ee53b42694dad8c0e36da6ccc41f29d6292eabd954a93e727cc21c843f216927ce84a8445213525fe0e287b692bf1bcc3d046438bf61372269cdad00ee3fcc267c2551f8d06f603b80710ac63874a81807700e206f472186470c860da20dec1bd0aa601dc03885571c6607fe20f9526837b01c403b80731b8a05cc2d1813901d600a479d8e031b3207fc6e78199037a4f9c4af41ff80e201dc0398dc502e604e479d8e031b32168c67880dd003a404c05e80bb12fe133c381807700e6167caa88a4b02fe27cc1c587b70c8207fa267c07700e2133c2698e41086a38ca4bfd55112fd404e038807700e637140b985a30272257c714c60727cd380e038807700e6371408f8e031b9e07449718f2a9c070114038807700e6371408f80751bee03b40758029033243740d08149100e202c40887f102be058471480c706fa) (ReplayFast.packedGroup 6 0x208c47c5701a92e1cbab7fca1d06555bf611e867a8a4b147429242c180ee0b02a31c6070326518ab7dc1432d8d5be60c996b0adef0d7c7b756f58b3616742838626895b144425656f380b2055aa32c14328c95bc617794c8a1b7436c8b956ef8b663262b76c7dd11115bae08c81fd01e614bab74d0d729055b9e17f8728adcb152c3ac56e389024e0ab70d1b111395b7e18089148e570c0439556dda2d21772b6dc023006a055a48cc8f512315b6602e81ccadaf0d0c1c05397870e4e5c1c156d5860a1ca2b69c3010e515b4617f8b7d860a2df2b67c8f7128e1f0ab66c92b120a19eab65c50d0c1618b2a49c77d29255b2620b847cad8f0c548ac56c58b5e5952b61c41721655076875941cad83073408580bea89f14dca2756bf8b4e16ac2d78ad0ad7b1dcc3df56bb95e216a42d68ca0852f0bfc14b50158ee64052b5cd21b21f55ade17e83b295e32bc456a85a515c925760de895c804f026c01396aead6b5aa41c0519b8232466a5ebc5130a2e2f5ab59c5130e4d5ac61c696a703c20e0a910c75d24415abe1c18385013a5aa2b56c09b013a0e12b55c0db01ca07f2b54c323064a00ea9e1c097278545663b19158ad4f073408581fcad4b1daca405591ab221772b02c5350e825812a7ed4fd0f7d5a8e1118328a82f505c90a56a18c0e5a0e2a09682ad3f57dc1cc94fcac0b58142b9569d82fa1782b4dc7632d255a660a281a6ad2f088cb1d56958ede4e32b49c8f72d2322141dd568fad0e06b2b46c03b064654cab45c28f065d439e3b5921521ce249439f953cad1318348f556878ec64e92b42c13f2bc55a0e2e2856cad0302040bd567f87f61382ad6c75d2b5959f6220843b085e4252b3dc755070159e618e94b4acef04e40d55675879259ce0308400ab1f1d74ac755ada71a1f5439d95acace30c741d18380acdf1dfca99566d8bf2150cb35c06300be15ca9eed19302fa4f72b34c39921e5599e3b2831d0ef61d62b32c2291a594bee1cc92faabfb57f42cb566385ea0eeab30c6fb11ed597e11492faa33718248cd565d8286156ab2bc86b2cad596e0318402acb314dca2256578e760ca2b2ac1432bd1594e08580baaca31d143a3869ca633066498c8384ac9f249409f86a4a9cf044ca7348ed91da248a8ffc6510eda47fab26c3932319592ea3e832eac930c743bf83588bdb17b43ac54458ec2511253ec14314f954fea9f90d2ac8f28741975645814206b2b21c5c90c995906467882302f158fe3be84170b2d58ae3b6962aac7b08acb1dc31506514d0e2fe838d26855556aaa87a0a7274e4c3d056398b4e0514af45637837a276ab1ac05b017958ce1cc928eac630bd415f562f89f21932af4d4672bd1578e1cc95e2876f20ec446838b22960e040be839303520edc05082f5058558b610f8328ac571ab43c35629ab2215729c6c7632719589e946894ea633066498c5625873230aab11c31d074a0e02b10c76b0ee23362b0fc38103ce0662a9fc3152a7d58763be87588fbf1f7c2cf561b89f214c2b0cc7770d4d585e904832b062a304ab0ad5d322e5584e3de87150c59584607983aea70b21dc3b59384ac1f1d743af8c04947306f451c4a05837a2812ad7c3992b5d5836174960b83ce0eb2723ce470775582608a8088a72305f49c85607806e00940ab560582720caa292c52501ed580e0a1832aac031dacafc55ff8eca1f143db55fd8ea61a72afdc54b0075492e9259172abf3050c3c455f78ee60e643df55f5827205f40e655f38efa1a9aa28c76328a1463e904918f242957c635895012b07560c4a455ef8ea61d342cb55eda2ee1efaaf5c1e5025a0662af4d1732b27249443188c72b25579e3a0855aabcb046429855e38fb651e2af0c6bb0e51577e32886ab0de6516a9d7d3af0ab954063b89500abbb507c39495db84a619eaaecc7790b96165aaebc7770d3957568b1832e8e471c8c38b8f46aba71a9449255d18a6e528248bc54d0eb118f631e8916ab9f05140a18a7aab9b1d4c0b58136ab9705acae4c54d026d571e50e83baab8b0eec915878691df45a447755c3804a08caae0c0f103f945d69c89175240556fe3198723077556f61cb8c62ab7703b401d55b98a46174c32655b7a1ae56a2adac06309c156ce29295b187ee1382ad7d3c121a556663b983992b3156b68b1832aab571d743b08bf2ab531c1ca1755a783ba03daad2c8f7124a4852541c143028a2a0a4dbc1bd136d568e2d285a71949568637994738ed651caacfc7790eb1567616f830ea8cb157ca32832e945306f4514559b824e0562accc23d2029565e0ee81faab2b083c11955938ab656463a0832aab1f1dac9c65221a4421e2a9b3c06326cd47060e991c0829701340a555718ee255c2a72c10329c95636088808a830703f40c154cb8122532aa4ac6b7292950d60369434a6f307649bc49a98de626a2653c50d194d41563809054ab0f045c9ae4f2b82423caa97ac04725e9539e17094e6aa4310cca9054c783aa531aa54c5fb295152d63b394b4a743043c9d0543989ea50e2982c0ff2609561608d9422a85b0b8ca16533781fe4cda136c2d504d924f616b893c927701bc49d4939807a24e21d5c75d07554e2e2fe938aab03085cac0552789ca549aa75c1e929d5380e0f48e02aa871824aa1551385ca441aa0fc6ab283d52c61cc917ca91307bc93753c78bfa)) (q (ReplayFast.packedGroup 6 0x1bfc876582fa51213ec2cb51cf83ba026c08c91ceb05b07740cb497f838e25fac15c70306111f461df804f0fa160a60db8198b04f467412658258d1a4ceac11c1d91b9d608627994deb03f139ca6f581d813a0b9c07b581b89da0f042055335887a128c99a5819825a380ac0bc4bd2aea02f402d9054901300fc404581583b2059ac09c3bd0846155c1f35811821e13e425e80bd004a126aaa5c5f92a95603e802833520bd603632993acb0170c5cb525165a2ca069ac04c839034d52c6a5894fba9f65e9ac03c779143d601608283baadf317f4b7c5803832660061c68382afff120437357fd862e0dc2bb9c427214d456eafb977322b55fee03a80730eaa1d341ac57f98b9650129ccc38b2731577632886f3128e25244a588fd12121f74aee57f7a75a09f4b3d53ad8e024eb2bf7c35d0eae1672baec6992d7556e630095b8a9cb139ca7257518ef25fba9b5c0b926d5583e2fe9750a0ab0e2c82a52f581fa4bd2a54c6ff2951561622b9584a77717dc9dd55658bfa5d7284fc5f9213d44b63b1960e87ab0f5489652d1821e4b428e6c06b23994d260879348aac70504ab2551780d6558a26dc2552a2d136626d87b109b15fd6025842f077a19842ab83eaafe710e40218082a377024c8dd568b85265a2a14ad5c724110a4e14982952d215a2e47b87d5110a458cb4583baacc31d7cb3057f18ebe23dabf7c5c90f2d5fb60298088afd7051490457e9823247eabf3d1972fcb459490453c1a7821e1abf1c317290304fca4057e18a6e05048b8c55b22e2465abefc2e528515bfeb7f97a69e433c8471081711ec95f76306917cafb7015c00257d98dd243a435357d782d65572beac16b0b3a5ea42cd57d382d60d62be8d03d2f255f3e3ab93f2a62f1d3c3a88136a5c34b844144027871a026c04e80e501ce4c5c01357cd821202fabb5c5fd2ed556ee07395ba8d2f1a5c3ac455d8a6e1572558c39715615f2e0f783acaed75dac2fa862303d203dabe4c77f0d455f1e0f093ceaf8b0384ae057c383ba4372be0c32121b95b963c096e4abdb0e5caf69202af7f06cc9ddc61927755ef618b90acaf4b088cbd257bba1ae1cc43e049178efa245a8c5c1e123155ece04d809d070d42a61cb97a4a03f0e4cb5b4fbba1524222758d01f1d623eea812d02520660a2c7665023813e5eca7dfc62729d63ade0f783829d473a8c8118ec1051a3f32751cea305120a3c75b4ea39d460a2c7df50ad872e0dc2854d0a90f7642b2a59d03d29655d760c8975ca9671524a5957b985be0b9437457b785be0a12bdac2fd04d14c160249304af670f2401d57b187aa126abd7c7db06515eb6710903304b24012ad5c7632b555eae176824aaf53141c20e53eb8ee64faabd3c39707695e96b5b8a1d24055e8e0c685f0aeff5dfc79457a18efe40f43ac4c21aeee3082bcfc39718155bbe01f8082a9df5bbc6ef94ef1f5d5e761118266af3707bc2cf579981c2037c1d65797a0663f5c1449024af2b0d042ce457f8aee15fc89857938f02245a81ec31f20795d8603a80ed2ec14af602e92bcaf230d043ac578f8b0e15ec3ac577d8a925daab77d78f2ef940f6190803aa01b13f42954e2fa07a38bc12c900cad770bbc1254c95ad762b3c2da8c94ad7716bc2d38ad0a1b71dac86d45638ed6158a625c1e32d4d3086625839f18412bc6b5d8af12dde3322bc7c25f04a637c2bc6d2890b3d5e2e712903504b24022bc4c7810a9a0c843ac57878c0e151c01d814d0add5e1605c9484af0752941aac7810eae0d529cfc763273d5dfebbf8f6aaf030e5c1b7577f82e238b2bbecfef29de381abbdc3270795000e0378002aef301840ab577787320e5c60b577582da4fd2bb9c87112915dc630195feaedf04a40958758aedb07841d65759aeb23fbc12e8e06a6d718249b5576b8bfa17ba1ecc54b07b15da618294feaecf0db47c45765872e56a2bb1c3052eb71444bad576180e603ac1d68352aebf1bd43d0575d8aa217c2352c6a512215d6e37a93b0aeb3096c1328df0922b0c1448a50eb8ec24e0c37a90eaab07560caa3402d803a00b40388077080a11da866c80510b643341358381072643cab91c7d5226e458cb9157578d760e641d54a91aeae16ac2d78a90aeaf2e1c2db8a94897712ec3db57558efa1a7a6b8cd7106515d4e2ce93310b2d5d460c985f4ae9f038406f83ae830701240c1574d87320ecaba5c22521995d261af8798ae8f18649e35745a9f61efaba1c89f117d5d063bb87c50ba65cfe3678796a91f0f8ca47573d87c2523e362948e8a4f149c28f80f6ae77181c2b757398efa1d64a97c6552a5d5cde1f98572ae6b1d042ee53dd924a248c46d90d727ba1772335c8ff22c60cbc19481390e7e19ac2b957338b464f9ab98c5c327cd5cbe05084b292170c543b9890aae5b105c23a572ba466146ab94c75f21e55c9e3aa90b2ae4b223c3f657238aae0cbab90c763062a1f548b196a2ae3f04e4b8c5487a90e243ab8ec39918615c6e47f941eac070c54b01432d8d7e0cb2b8cc5c527cd5c5e367890cae2b16a431755e78e721772464c5a902861f548ac88c92bcd5c3e182970eae27172c3ce571182865552b87c6bf0e515c36346859eae1723dcb84c885247919ae1ed866a9397272c3175177a96245dcb1d57078ec647ac39d9158a2d745aca3657058d5249f693e872eae07) (q (ReplayFast.packedGroup 6 0x2b3abcfc3992f3d64763bc85c50f2d646e6f5826104c6095c6f74dd984b637625c2c6f91709391e723862eb23310b42108e3cb22f10dc85845e38226022a25fc4bf0bc661cac23c4030072611ac8ac0230072100ab0ec5412c390a6e42d829ab227144c3195911828a4562c04d809126d643e3789310a9231b24a48590d8ed6250ac85c75d2d2564263809310a1df1c0c8775907a2da1782a6bc09f013a535aa0cc6f728315bfe18b96fe93e71aa421989f2a923524435480e501b65d440fe590584ba09941318facb2071fc4c80d1d530355ece18e97b2b1ff027404d98fd863a452a6edcddb31fa36341448d92b1fb0a2c1468ddcaafb1d44abe52798a8217042ce493b927649e4a634ddb9b22376c1478e00aba71b0c11495d324296186529934709b94dfe01b854f26fe61842f758fb93522c1ac7cc38b054a0b8c1c381e701ed5f7e36197deae8b0e5cba297a6b1ef0c6409d832aa027510c80986e8b1eb0e5c90658f38ece353c9608d50abc31bccaf058ed99f663b46c058f182224a5ac77c60b27b54396872941eb1db10b46bd58eb8d761ac460158e983c24fcac73c1a126f554f6a9e873f0cd1639608181011aa9638e08f81628413080c1048328b1bb164423b58d389864df2c5dcc05044a2db2c5acbfd044a2d9a97ec06325fa100ac35c22904462e92b32c73f06514f763b286d2a273115c36b50e7b0d6020a68fc7650dad342e44d88d08aab168c2aa98b51a3e16bc2da8177227204449ee96651a1662f40fa4d0b8222022c949876521ce0da46b38d0b08e2117c6b18a4b1ac159963b38cc504522fb29eec11101165994c5d51398aaa05dc3b2836919d5347e0bb817322724f7468f58bba23248b402b8d2eaccb4a4c9168d031a6e11c422f8d33149634c268fc76506d2347cc2a8ceaa7bb1d943b390e706d2155c6758bf3199a48b4b325139b1ba62ea873c76506d2359c6af8ceb03e644222aad8b50aaa1d94557876715ca155c57a822922711d6e37990e68aab62d42aa875b31c51556c5a85a30e961ebc3b38ae10aae15542d585a715a62bb490a98d30c1618648ca8ae927ba2af41cb8ac8b1a71eb43a287a30e92165cc69864cb1c71dac3799222b1c312f408784f90a59637e2048596b1bb1d942d7814302822c5ac6dc6290a5d636644d8890a20b4414c0d58d789861012084c47b08fa0424c6ac4cd26f9634e22684571ae54dee07f981b09424deac68c7ef0149633e0eb8dceb19b1bcc328945ab197045c16358c982065fcac63c76f2781568e66695a319ad630e2d598c2b18b327cad18c96b18716c466258c18b5e1aec56958bf8d76325ac5ec7450e92078c0ef859a998f331c2da8ae2b1771d943b38bf315ca04fc5a84aef8b4e16bc57758b996a2050c58b58b58d7e62d43b286c9180a050c57a4109821e042423e58b78eca6212c5ac7650ece1afc3648cccb0270134c0958b38efe0d72c58c773073e250abcec7012dfb194c37447758eea5bf27b3d0091ece0cd4830521fa43e5e72b18c395219e0ecc1359630b15f12049ba534f8ece0e3c9a758adaede00eac55c15b0bdd62a613c914aa5df008c9775899b1324f9ac53c4170d395f7e11490e6afa304440fb5701afa200ea9c5c50b2fbd3fe6b80866c9fd3124c9c54eb783d23ada7f1c5492f613ede30486030bfa32ba6f5cdeb1f6e096412a8fd09f6f3edc12f8ff89b8b01a4035806f1b893f867f48fe309d63f827f4c4e709ea3fa2826c4e709d64132c52c039006200ac011838d2d69628e3b385f90f6d62863069546b07b17dc3018198af9b181cc1e4b7780a25f325afcb7704522d7ac4fc54127ce15b4c4ec06122a1626ea0085ff0b826266030856c86370e7c18d836e8bdb17b41c353ed8ede4fb2553c7610ec62a9ac4bc6070ae55fa604e82eb2fd1307e624839f183d625686783952409624ec498fd9206a094c8045893b126098412b8feeb1273f0412d8faeabcf183486b91692bce1ef2c48c6050ae9623e1f081feb11b0464326588b8ec223dac44c7c50b9e1e5ac42c6c93109621e11182251809621635f86b519b126b653789ad04562742c41c2591d596206159822eb0ff093c1258349233961f601e80a2b0f744c491b58798246061213fc70f04fe1ba2c3bc21d05094d7e0f3837d26bd61d62eb98738a06533ac38c5d7033161be3408758b0db5dbc0a8586b8fd223542dc5869878213b42065867807a020ac32c6f70de62e22c2ec02130b9618e18d8370b0c307a40cb585f812a024c7454edb89d613d476d585d806e1002bbdc039006e5deac2dc8990fed4d4e08a9352b0b301541195857871e1c04bb854f18f2e1e943d494f1061d6156088935cb0a704542388531297a14a427c84deb0a308541738248b09f609c127813101e205bac26c1df2d4d612e0298156b09304440fe5627ac4e56a2935c2e524d6440ab17c49326fd1c26384860f0f79468e177824e8c37186cb1785ee846b018c8d18234b08f018c11a57518f8a5d42b89c7792e256116281849ab0831d5c3a8859a9533610454c85a71529610e5ce8ba70b522a72c20c5b50b5e2e5ac1fc617030a209c473583d8a8e15b2482c905129560ee24c85eeb07315342ce51e7ab52479ca0f55a58eba5692c1bc0632045143e25e850eb06b1f142e98796a2cf1dcc8b3917cb0670e341c1874b3063) (ReplayFast.packedGroup 6 0x5db416d8e790a0a39bc2848e6d0782142c73a82d31cc60b6473480d7023a0dac1be8e5d0bb2531c41788af091146b60ed8edb068a39a2377c1d903aa076c72d8e5d26ae39a22cac0690c5613a4cc688a9117a2504cd0849d2202175c06c42179a023b0c73a8217043264fc739862b1cf2085473182d7012a13accc680390dde1074c12841f08be39ac6c58069325a4ee42a4919d0b2a396ca0a81d9235a5fcac96c4eb0a1a39bc79e99a1077e64b2377c5010ddd669627584f509e239c47368e6f013e247acd1c4eb05ba4762893ce6903b639d408b9126a86b01b473180951cd21f8c3f388a9286a39d473391279cd2075c72d81d31cba04b403f8edb224e0d040fe81b30702186486e59a1b31a14347378f3d09ca146a8fdc2e523f56676cce8e61259e667eca68e64b33b010c1de84f5084619bc20688a50fd6475403785a324623994080825f0106397ca0a9247068e39a4c288edb32de398a967c8411b16046c03f8d011cc20ace12a8e5f06120acc15792ceb3374a6c733599985ae09baccbd22f1cc1545ea8b840ab32b045404559938fa65302cc8d7f31cd5663e16c8014b31b040ccaf598b88424c3203fd95f00fe398407882593313441c73259878ca61b8c34f5985896e14b2cc1c10132bf21046c554e7b2a639a29d5c68d049501fe03f8e5b01be03c49d58d8b2232008ccac8248a75701fc72d80f11cce660c1a3958880ff03c4a7383311082362c03f995f010239e4cc181dd03c60834a1e93ab1cea5d743378e6d302a13cccc054e781be03c41248023041a4464cc18d8a80ff03c46c5807f287a660a03fc07f03be396a03fd9851cee1a1c73c868d1cda13d46c5807f1b16037c0788249041a397c12f995480ff39b473c866f039e0cc40b2881b114a1044209807f0026005c8e682dd05ae539c73459859b16037c078826532a95e6e0f5979ab307397c12f92591cc9660640d88a50821657e0ef941532be39dc07980df01e2441c732871d1ce211b4932595f81be03c438d9955861e3992bc6c0131cc6104c337944285430a8418554f186620922a74c1171cc9539ecaa8e62a6d3045c94c493d89ca0efc2424841927a539c42093691cee5244038922d1cbe0984caf8e651ce20b849a9978ca9cf21049b48e770222399c916808b1cbe11741308e6529ce0d24a788368927b2104cac91f2908339849b48e77108239e4a74893d1cc953a69b4994e908321047305369b30239b4a748e6126d239e4420d22d1082397acc0c45f2b19210612995131cc900560eb806b066a00448ec87cf107e005411f4011801e0044420597f85920b841718e611cd265f6103833532f708fc40b913eb2f339e407a80e109d613d427b8e711cda39d420d84170ca6504c30c8530869f396c1a78e68b2ef07640ea8e5b26de3972cbace67248e397acb9c45f0d1a297c20e597180e2044c07b596f812a0b548ec4a73879629cacb6c71d1cc9659e088825f1b1553a69b48e7905de1a1c125802322354da638299671cb64da4cb68e64a6d34da473584f529d239cca6f88a30fa6455472f92311cc20b6c33b8203047e0cd49938e68b2db0444045847132d71c7473859678222659c73884710115659e73c811103be6524732911b003e659ccb4c0f5220d659e03892750ffa39844218e62b2cb0084002595f84c609846c5995f1cc9658e3928e64b2bf657ccb0c2e52abd657e38c8e78b2bb015c88d595b885a10a42108d8b1ce6445c7355959868e399acabc4f508216556c2899538686399aca8c4530119443e887994f8e3639daca6c25b04a6096473b8e5f1b161c748878e70a6af4d5c733594b84be397aa44d1d508213b6e90c812d1db6397473281d503a639d4734940f29124ffcca4c71d1cf13b6e9b78e5d03a639a408b940e9087210c73b893d84ae455472f48438bc6107c9b48e6b08be11c47368edb0cee0ef4421893d066247cab5fc677077a13d42095283a7c65ff292bd2830b41060689f9257030119f6341867cad6f1144a824c95ad6e2874b514af195e238e421690a295e310842138e4c95bf2bc464a96bf0b6e16c456f59478b5e16d4662594584ca097c7f555bdab7a3232ca1cc7b072e315aca0cc1f183a0e7c6234c1f87320e5c6094c15983e0e641cb8c14b27f160c2bc87589d8716242c7919c9a0734cc69784a91a0539fe1c58ec29cf739ec14682891cfd39ee73d828b1ea964f663e8b39028a2f52c21ca99308564ee27080650c120552c9cc16d326f1e042cd4af9b26e64e457d814315f164e609f814116c564de54a8a75028a2a2abd1c5fd2f45506e30484d69f7b506c7974f3d9f7a3cf42518e709f7b12a424f8e6e9f7364dc7dc82cf1f7964de16582d51f8564d60a18be6b26733bcc6b8cf2b263009420e524381f6490ac97c05902b1635e02e876731ad64b645f992b913e1212c94c06102b1635e1e498d6b14f1d1c3a298a6b24f33dc2aa8cdcb24b0da49f959238792100ac8dd1912a2e641600b840ab1075e2c7ec900904aa3892bc5d78b04ba095c6ef578b9f5e098c6f84ec3a296079c1c04ea7950e2d3c0a18b149b273b0c7538d9304b6363a753c25d04ca3a9a761cec33106367a559d7592f152ac65588ab2a7ab14dc9ea85daac33194cb0c4deb8266065a6eccdeb323664146ec8deb323664146ee5921822a5fb2c8fc5570846))))) (q (q (q (ReplayFast.packedGroup 6 0x660c1d080f7000e39b413683b189ce4ffa136c26d1cd200bc11f8e6500f600a403f806d02fa00dc01083c306620ec4b5495c88787024c0368e5b03a208fc7329983105909b611f826d1cc908fe11f8e79005200bc03f82e5066e49c41d0c23f1cf201b472d81d10126001c736806b26ae138c28284ff100639bc73888a50782656c205426d80f6660c1368e6100da396c49f80071cda00a4017807f078501eecc1823f1cf209b4730806d02fa4c5c72d81d1000e39b408e807f05e20bac7348e63066a0db403d8843031213cc27385d71cea39c48fc854d23ed08fe1368e6100da396c1d0887f1cca660c57b84891b160cd411f8e6890ff0e840038e6d04da398433b806d1cb60b7ccbf8e628743001c736826d1cc219dc0368e5b023a00a4017807f074221fc07c998d066603dc738833509fa13e47348e751cde4b7c49d487f80da396c1368e6109120cd473483a100fe0eba244c00710fe39b21d0c0071cda13d41368e610cee01b472d81d101264d5c08e83310f9e0cce0038e6d00da396c08e8029005e01fc07c998d01ee39c427e84f91cea4de4737426d806a09b419999831e663992199c17d04da0ccc01a83a110850cce0038e6d00da00d427a8e7905de0ccc128426d806a09b41769953049109b6136998d330639c473282e1267909b6734826d1cee1a043438489000e39b473c887f89ea210e0368e5b01260744416c11d26ae1f3a244c0071cda39e427a806d1cb60744049806b26ae047401b80350662210c73299830492614492680f51cc6209c1b681890bae504a136c17d000e39b40368029005e01fc354826d05de12241e1c4e309ce0f0a244c06d000e05f4354826d05de0cdc72d81d1012601ac9ab9295228220b489f426da62e5c9c34e8753026d08fe171816384b239920afc06d1cb600a4017807f2516046c7349275066a3982003c00725aa399a003c06d1cb64d5c08e800709c6141c28084fb1cea39bc73881d9012e66343e7400780422afc0038e7102be58246c5415f82be399401b8abf083a0964730868d04d9057e0038e71006e2afc20e8029005e01fc0af811b123e47ec3fe9978800f00dc55f841d0cde01b49ab998d19fe39d42be8e731082362c2448163282a110c7328819228221fc3e987e91cc2020c003823e891333fc73a857d00da058c8a094150fd2443c2444cffb31a00dc55f841d0cde15340368e5b26ae047468081d909d21f3c04980111cba3984099869a957f01b455f91410fd221046c58cff1cc221fc73299831db639c4887941508b609b2887d9832fe6099473598251ced3b6e22a8457089a505473b925b1cd521fe01a807f02be0b8443f4cff9082362c55f91410fd2096467f8e650192057a67fc06d04ba39dc22d845708a25054cc88e70957f01b472d8abf03b239d44208d8b02c701b472d811d0afa50540b14abf80da396c08e816682bf01b472d806b26ae047401b8abf05ca0b8417182df1cf239847348e6303ae02541ad91d9331a39c467f845508ae39dc33994c10fa6116440c8d8b282a057a67fc41d0cde52fc40bc81729812afe014802f00fe49c243fd9a51cf21a64125484385c220b601a94f08cfb4d5c08e80350f9e0e86198824c82630bbc34c813086670c84ae4426d84ca39da098c251066244fa03dc82d10fe214c103833504da0bf41d0406d866601b473c82ef1cc2008407082e51cca096488c8d8a80db19f4199812d1cba024c098812f26ae340467f8e6505be0b847318e611db601ec4218d8b04ba39dc03686891cd901b6730806d09ea4934cc692cf1ce101ee76d833319fe39941708e6100da04b472e82e31cd20b7c731836d025e0e2433e809326ae6564926910f1cda19dc4218d8b00f62afa887c33319fe399409682e31cd204bc8ab99a09db704b472e833319fe39941718e6905be398c1b682e11cc2081c9ab91e104e533feca68e6119fe362c01a812f026234041328e771cce0d1c126868b30dd33fe19980e126552bde1298e5f0e3a443c738467d866603d40968e5d005200bc0e98e69108250b41768d8b1cca122612c8e60866700bc014807f091203dc1998e691cce0d14ba7448989124ee4cc68e711082362c08092cf1cc912261998e690912399c1a28eda8913138c07193b91cc201b40968e5d01264d5c40188af091239e4ca699548913138c284850b0a0a39b473a84891cdd0cce9dc8e6100da04b472e809326ae074c19983370cfa138c284850b0a0a200c7368e751cde22bc244c5d90782122233ec33327723984098812f005e340457b867d1cee01fc12d825d1cca65c46c54af78e220cca1e1d3ff01ed0cde014802f00fe03e4cc680f709fe39c2199c029005e01fc73c833301f2663407b8e7109fa6682199ce79025a39740e993b91cc201b4049935719fe669ccac880123b21f4c8ea99a91cda19dcb5f9439082639ac20f8019078a0f0c11f833706665f6c73387431b16248c218843301021e147398e770f2a2bdacd4c5913341669e3be8131025e34043298758b3431eec73a5959825e04b427b84f51cea455c73653b9b2b24ee234dc6930d361d62c9fc03504954d5e9ab993f29ce0c8468082dd05aa39e473186e12f2564fe9ab82c9277300d4124469782ce450cc0d46918d221a5a9abce6105b239a41668e65005e4d5c014942ca6af398416c8e690592) (ReplayFast.packedGroup 6 0x3994733833f0692652c1068a7285cf045c03f42b38b960da20b1c8411b1601fc08b8162802b01fc08b8e65002a001cccd421789f2247a03fc2b3002a0acc10b82ef1cf265ac10b82ef1cf20acc4208d8b00fe097c72f82651cee399c22b846d08c639b47398e6b333a0e8203fc21705de39e4159994f0566340403f8e6d0d1a4d1c1e982e72afe5b94ac08e6685cf2104ca58d8a80ff01fc15988411b16097c72f8243841a3b5a03fc8411b1601fc10b82ef1cf203d4159825f1cbe399c1d087950c8e370c295407f842e0bbc73c82e71cc602541768e69059203d4159868104860cdc737891f1cd60ef403f43379cf2398c04a83c100ff19bc27a99831082362c034800700fe340412f8e5f1cce3b5c7358427333a103473991d506a247640eb8e5a842f01d415999831082362c034807f042e39c48e88e6f012e0e9c73684ed0782099412f83371cbe399c73c943d248e56241a382d10cde39a472d81d70fad0e9e10b8e7100ea01fc27d80f70066524473b868d08ae4d1a10bc2b305ea085ccb18e76842f0acc10b834f8d0e652210bc2171cda0acc17a807f32da092c1a794b6842f1a3410b868d00fe1424a5b42b39cca20b473b82b30ffa39c42c38e6105c21a341d345878ffa39c473282b300ee01fc41e858709d6139473c8e6f05ca027c07b45879cca161c9428e788b0f39942ca867d1cc60b4c3fe8e71331a21046c58069127602548ec883f2982200442982070b0e0b8c139839f1cd124ee33e8e671cca4c54893483d8cfa398c10382d31082362c73387fd1ce2663473282b300d203d427185070a1239d473c8587235a076472d4587812a200442985868cfb21046c582550cf91ff6732807f105a39dc15984fb1276398403b87fd1cc6081c22b8531047e0cdc73c95850b2a0c24c158287127e20f48f09998927f0c244208d8b04aa530472f8331055e399caff836092770b8434694b685670accccb491f88c66612159c91f1082362c03f8d010565247e7368e7109ce21046c5842d331a65a42ca8069123e398c1878e6705c639a4893948932dd247e03f887fa9ee1ff2377d85123520b122cac82d1cee4a1473c922f1cc219dc736866f0daa107c9178e61105a39dc9428e7905b601fc03b845708b611447388e6b0dde1ff443f8e631cea02542ca487f80fe01dc3fe88411b16010c738998d245e3984275887f013e03dc2c882e3282a50d4041487f9ce201fcc96862903f91bbe28385011cea39bc04b859588a239ac22d8e73083e21046c586ef0b29210e03b80f700661072160c2e5058120b64208d8b04ba48c47304819a33a092a40bc0572231200e0448a5f326119f67328e5f05430b7c150458786160a1cccc44898a0a0b94cb8441380ae4c0a1e1c4e708424b4a1a7ce790a0a39bc2858e7532b60f0404b806f331a138c10a8e630596470ccbb81d903b60d3a1d3c3a70a1239e410b87191ced085e10b93aa874f045c03f94b682cb01fc283816505c2045ca5b41658afa141c6808e650b223b0c72d9415221e1f8c408824d04960cc4176816503ae39a21d0c4f505a2660c1d38e63012a0e847398431248e55fc73483471cb650540eb991a874f510c1d0d94d1cc10d460b7857b0b0e5e4219bd5131cca39dc27f807f108204646c582591cc20bbc34394b684db0f1cb5b423f8a5a1804298407b8e020b1a008c11b23f5001e0038e6d00f6397400884f309da139c73a8e6f1ce2057e2f590f880db058c6c54011802266241368015847e3982008c26d1cc2001c736806d1cb64d5c00883371cf219dc00a8e6905c6667a008c0f504da39840088e75000e39b40368e5b023a031ccc699831ce239940af82e505be059c73c8e63103219dccc9433784da39840368e5b26ae047417882eb1cd2398c0eb8335250109b64208d8b06a219bc0368e5b00d609b41708e6533064d5c1738e63012a0bb473481d723b2475403d8e5d026a04cc0038e6d1a0210443be8433066d0d4613682e11cca660c0368e5b05da39a40eb82e71cc6025433e426d84da001c736806d1cb6047401a88411b1610b4c9f866f082222848a08249066252fca7343378eb21a0473b43338c52146a136c0111cea00a401792891ce1004601a80111cc209b417694f10022398413682ed00da396c0ec80071cda01ec72e813502664d5c08e80351a02605440d88a506661f3c04a80970026398c73784130cde094437283510eb10cce01a833284db0044730803504da0cdccc18e6505c20cce199866f04950cde7348337000e39b408e806d1cb609b4c0a881b114a20540088e6103b201ec72e813300d64d5c01a87cf32de004c731841305ce19bc9f98250866f001c736811d00da396c13698151036229440a80111cc207640359357066e1f3ccb7978c866f01ec72e81351a02660c73282e130fe19bc199426d80223984198806d000e182c03d8e5d026a00d4860824c802301b472d8011066a0e847344011847e39940038e6d04da39e433b833700da396c0ec9357023a0ccc00887ce874308fc73280071cda09b473c8677066e01fc19883ae866f01b472d811d05be0b8c7318e69066a205cc0a426d847e39940368e5b03b201ec72e9357023a01fc172833704da1f3c19883351cd2045c1d3818f03e909b604a80971cc61b8c737423f84b2657a03dc02f047e399403d802900fe)) (q (ReplayFast.packedGroup 6 0x4d8c9dd419d833a17d2bd1c39f22f95b4e37b96d2af2710acc8c561d8ece58729bfc48f26fd4ce60f19338af23043cc0b461b8bee186abc6c6032f7d50de12c9436aa8313b4aa0566f88aa59babc2c49f12795dae273998a8cab1df432a4489813e1222b9bc1df23dd5cd63029736a4ef026493b427f8cae09fab91c0fb30cd143e27c850eae2305ccc11403380ea6072013c033004d56e63e295b89cd306fc73456bf88de6482736c1af1cd95ae6048985ead6f1504c4d419f83ca067ab59c10f31a93efe2818fbeab671524bb5472b8dee1caa899c7612265242e3b1890a853b1bec14e4027803e009a055c0ab2b6559be27d8f52910322046e7564b82164df2b04c75d0ec62fea97bc44d25ed3fce0858ff2a307017c8c155fd851661f2afdc38d071e5edaae4c4f9330955ee0f393bc95e31d3cabd47d78fae2bc42188429084638da3ebc7d72b9210f421a8e40ab9342542218e328faf1f5c84b5537aa6e41b2ac2c14f029a54ba176c2ed049d07b62e281ed233d55c64388338aadb1c0c8765553860a5a4aaa2c70728bd546e22d9504aa2718348fa54f18c0e383aa74c7052b05539e37a96b2a2bb5404383915d0e591f86379875f0fc25402a6ac7710e0e5774a804e618dea3982a23c761288d52de3be84172bf9526e38383aaa913105c3be85410b2d521e38b83b2a9071c0c9e247758ca21dd2a40c6f70fa950fe99584aea16348acbd347d78fae42c214bc6f7052d50d6c46852d0c9950ae18e81333059509e3be859ca83b45140b754158de62cd29ffd76b092e03dc312c6252f45370e17f8dc2a7a71d7c3b08c96a7731d943bc8fe30eb14eae37693798dce4d5e17587108e4f521c393533f8e0e1652980c6050ad9474e2b48f5c909f02544274f538c8e474a73ec061260139ee7a98e7b1cf916662a194690ece50042e0861927764d94c4d8127280a0f242cc921b26da1f7c18e966f14a54caeb5c864ca653045c0fe52d58b3a0494ba949058e0e56a4482867aa5a7592ca0f52cf86ae0d641768818a4f70c1493d479fab6e23ea2e7c5cf0f3d40d61829034a1b31e443db4cff8ca233fa5cdc76127a507b62a093e70ada01842008037079a0f1c2cb859d03da05bc86c94b4970f2e1c2d48b9b153521b64368338973716a435492e515152e1e96992d5259e168c3548b870d9e2e645cd86510de61dc438395dd0e525404489860b0c1a24243bc8b952ae21524c6f53178ede488e3ae9222a62b211c4428267076608e4a8d52e584521bcc3b09722a5ab4b9496a5303845249c2972c5a9151d4b7e2a493da951f0c1454752d5860a2de2969c62930854b3e2d285b315294a1602483e730b60292938c763100a1e84480886b24e14a0637d822b11fa218c938d6650ccd491e327873729061ba291fc3a70ea658ba917c88d2f4d47ee47b91f7910a5e9a620d30f188147463b19710a387253c3e048c98ec623228d6c5b127a146a609f8143166135c618b8d70a33b045c0fa519b8d0e468a8abd193227f251c43a88db2e6a0dc20cec197033a07a42f751279c6e128471a4f6d9d063db27aec0612c0e100a7a9c0a11cf63d4c1478f5ca21f02841458eb0a1e703849944ea79d4e43cc0a08145155943ce571813f17e1430644e87e5081603240414f33a20211dc790c4f909353bc609088089db713bc91f4e7980be016c0e64e77825657ea73ac4fb0b3d39cec5592a69ce34e948cb4e6f824e0662736c1271cd707740cc4e698216399e02c80bc939718344e548ef8c5e23bc2ed4e658c1a50fc2ee4e6381ea0b9416f941292631bb4162850529a11ace35989309cc3144493e461d8c3a5e8a72fc6ff2a89397601c828505d64b8a334c2290cd20cba72dc65b074d390e35d83aa9b871afc37b87072aa649fa6dfc70104fa0e2c1624daf8dea56926c5c76321e534065fb8b6524fe2fe267fc3e503fd331e1fd8dae95ef1e9c2704aef827e0a52334d47d0cd1195632a841b0d392afe19f82452f2629ca558d56d0701297e01b802502a124fe49f8b49027e2faa49fc14102862c3a49dcaef198d247e04f8503284d22be291911290833d8c78f81711c3d20fe37a86f3196120f60ee97d0905f07a486e482d863a5f02400cf2110023bc40bb8dbe900305d40b98da88ffb5aec37447d795e210e4721467d8ca61b422cac6f30d56194439394970cc9161e18a94808a57048c97244838e025e7415f870529350ec6380827d0dd90e9e249932c874303748cd8119306e13721a8c76128390d3e3819784869313a40ed88a8866f0bc4a1542e7824e60a2166cab107320e7c55c416580a64cfa0b1c4e901fe12842ec8185105e20ac45787f309060024052407f8e221414376406d891a005637f9374800f01fc08b8e65000e0b3c73482cd1cc2659ccba400780fe045c00380151cc22104036401580fe4ffc00a8e6d1082362c27484eb1cea39e434c8164802b0ec403f400782c639840038e6706860d7a003c07f29d2001c4208d8b04be096400a8e5f041a398200ac07f01c221046c5825904923982003ce6902c6398403f94e9000e0254731807f27fe21046c582651cee0d3ca214007802a396c0eb807f01f203844208d8b00d247648ea833705ce001c7328e6b04ca097c73b8e5f29aa50f4736866f07850cde9ff807e800f21046c5807f01ba036c0038d0105ce) (q (ReplayFast.packedGroup 6 0xdd41c58769071e0854310819b0c3e05540c0807d050e0ae40fa80f90222042c08b945510463c546d98131118b096478348238fa20e5c411813f30bd208e5e68aa32fc22f2a3e8c8c530862a82098c7af1df23bd478a8f411b66001c0e9806b059e00f416a8f3f0f72552429f891d1e9a139c3f88f37102a3b0c09847b9893a12a4a678f3085ab128441142b98ed243e210ac38f02aa060403e876907161ed43d4942b0c9a163c87980f303be078410a87b901260b547b5945500d6048c964981105560ae4b599141211a409c7ee9089040a1f4216ac38b00fa50ac3d487b50c9a0e3c879858f01e6077c0f08769030208543dc91213082167c0aa87b3059a0cc43c0835d05aa233c7a481a31dce604437348cf8ed20e3c3dd8f4d1eee068c08f98e31dd6204cc0882ab104e42fc814836d298d1ee6c20859f1f523e543dd82cd1f561e041ae82d58d321c4210ac7b50f52163c0f08155042a3ea47ca8ef90f721eec09f8141118a5d145e542158f6a1ea42c781df3082167c0f081cf0c9a05543d982d502fe24fc7948f49072e0e7c1b687bb18363c347a6878106ba0854bae42d5918a3ca477a82d5024631140c4839925c1231609f814117750b567a48ef50f7617647a68f3f0dc6440424898111e1a148cc3082d50cde1a64cbe8f069047139429f44af834e20d4418916322d25642224c17f027e45920c0c07d0ed20e3c1c581810f522c1458387b50f5e1eccc338b170ef25d4422481550a8212bcb5b84abaf7e627c4624449960a2c1c1cb8b0f12e65004586876108921934310861f21e6499c1d697a7251e3b4c84788850956231c58591991bfd112622493fb06be05b487c858fb11a07d2224cb05160e0e5c22483a906be417a224cb070f0218fc08c98670b3e61040fa8b1709f64d340f0975106ba115c346841c83030e3c1c584490c4206041bad79903e906061c58769071e1124310819b0c161ebc3da807d06ea18fc0fa81170b1e05540c088232f4e0e5c441908f2076435c38e87c283032c945919843030214dc2ad815d2c81163e30f87b50a8212bcb5b9401027205448a881290b1e5efc93c878115020d8c58c8b210732417a2c7c5410c161ebc3d4858f0eb2233cc8e8a8116422cacad785630e0e2c64c3e8b2895030c5cb7f96a5167111263d487af0f6a0e2c1c7876900fa0dd4a15864d311a07d40ef81e10b3e0e740aa81810892208e5998b31235251fa224c4090a1a619cbd383972dfe208c4438f6b02865d4445381710d52115c2248b3a83032c84c218ef51e523be41cc8180919f19fc99d439d8a8243ec2574375950229e453d83750ef25d441ce989f0a825a0cb8c97bf2d6e23162cd8a5f08a20544283812912890e761cb83170ec629fcbd3928f2f5e22144638dff0cc62a121baca7b30ce2a2203ec769071e0e2c2e485c122e201f41ba839d10472d5cbbb8b5128fe2caa1ced86730b62c8a1bad36d162d01f68b885c90b82171c3b4838f071601f41ba8aa130ce2aba1bac39d10462f141ba8bbc90475f84c338bfa873b2fccc338bba80fb2aec09f96ff270a5a141cd839d00fa31644fa8c550ed645ccb52924b124a248c4968741063220cc46d90d7104206b40bc80fd225e1f3caa384f10bb501f61ce839b2d0a04fcb7f95e928ce28046288c5d28d6231446790d7104621ac0bd817931ee01f489787cf0f7a13c49ea5385827e53cc9e483b518ba2214463946a95772aecbbb814530864e140bf8adc9577563c572980b1575563eaf48aeb158251ac18b817f118a47c485654f3827e4f2462c97e719854f261da8885110e218c49393c8a8ff53cca3551718b8217243b4838f295e0e2c1439171179a2f2c5ea8aa306eb05041ba5171a95e45c46428c7d22225f845655171a95e1daca3f8ac515862ae429b814522e151fe09f947f2bd2310aa57cb3316622ce4583960114f51da61c7838b050e605cc14989b277618643b4942b0b465edcad587d522c6563cca4542b871e1ed43d4988d03ba07d2632d6872d311da663287690b46605cac7536db0ce2c128b2d165241131961c798290f6a0e2cc4d97b70ed2171c9dd936d0c321524632878127ea52bc1b4942aaeef5ddcc5c8141027e2fcaa15d36d28566072632c15507520d8c6108f1918ca5dde5728a89028a2aba632cf1926da3d840b8982d32ca38623b4c7a90f6a0e2cc4d838f27764db430c93653052605c2a487b30b3664dc326940522421da43be850d239e09dc374870532965ddcba2872718ca1aac631594bae8a559cad257b7af6e5002ca4d931222164fe09b952eb27b0e5c49a91eb23e21cec8565239a47242b2c98d93d24122f52c0ec7af303964b697991fcb2430e54c315829871e0e2cc4d87790a924eec30c85c9305164663b087631795418e3aa92cea0bb4174815871d20c5637e11498d5862e0e5cbd758ab872e589ac0bd8170c32626e1c781f8b0df4d4c2705385a70a5ef2c0bc38f07161ed4c0b86f530dd61f63d7869b06b961be2a485ef09261bcc6298c7529725bfc5f35867a1624f42bf2d7e52d31617e0a28ac2b0b757a4c21d8431646050c53c5843828a04fc55d51678c1605748b35829a6da166ac0ec69b06b1605e1c5838f302a5edc0fc5815a80207e2bf9c6f315b55f063728758af7f1de4c4f859c85b30b6416a8fec8c37186430d9434af6f) (ReplayFast.packedGroup 6 0xd72055c07d0b461ea43da838f1652084c30f862103ea03740554213927e167a055c7a92e2e01f42d193fb0ed20e3c3da87b30c420944879919d03ea1c4493382bd0156084c37442518f021ebc128984506820f5a594d7510ed20e3c3d980770a02440459495b908a222bc31090f324cd2ca61e78a532a0a5e72585d7510f021504b5b94012aee543cc4f859b2f7e297c228861f207a251255dc6c30f5201f42d1838f0f6a1ebc3d98abb15422c2a590c1552d6e0542550d31f127e61042cf858f03c22a82585c7630f521b0cba8807d0b460e3c1c587b50c9a188430f81f52f32042c08b82bd043e0cbc4358b0b14461e82585c78102aa454c8a69577304a49e255dc5a31616193430f8aba961713fc55dd0f3262529ee1c780db01ca07d2361c38b0d86280e5018a7b0de627ea53dd4912b491b3637386cd0a4e094253cc037004a0562511c7231e261c5478b49eb8eaa5732411c6f30dea314a366c27728251b0e1b4807d0b461b0c310816d308263a2361c78100fa168c1c7838b0f5e5d8436185412d6e500452f81510d9a40f409297d7303a4b3a361c7a90f6a0e3c03e85a30b1e0e2c3b4819b050e055436187d11dee024c2558da900d218fc78f81f50206110cbcc810b022e3c640038f0f03a60b3c01e82d51e3a208c1538f0904e221448f087e7249a020c27388010b223c6a411cf0f057a1b8c38e8f248d8729e459185af165512ae1c7811103e90f361c5882314f60f344f587af0f6a0e3c3b4807d0b4612aca0081392d6e0a1c361832b10c221ac8f8892f15762c2c5118b389577485488849eb86260c5418b8aba8d870f3453d882307161b0c4f58313062a2aeea5a8c0893d71ebc3da838b071e01f42d1882309560a1c3619111280204e453d9159188e1b0437c8c41187d1b0e1c5838f0ed201f42d18823280204e43d787b5095629ec1e696b7062e482443091f113d61b0c511cc8502fe5ff461086cdaf120542361c823280204e453d831722b21b3498786c30dea31d2366c6c30d9a31aa4f5c38f1672456459a86c10df22cb49878b2e879b29ec3d787b507160e3c03e85a3104612aca0083cd027252444f5918f14450f3632d8653104601f42d1874d2a1e55dc1e68a7b0f5e1ed41c5838f0ed212ac1ed940102725adc2a08287007604942cd955d2f524c3c55d8cbd1642559c8884b21862e1bd48ac4abb8ec62aec18b920922b221a45908839232e5052590cc8516171dac84c4abb988e63346244ab9af52557253dc38f0f5e1ed403e85a3104612ac467cbd5119e1aec5e848cfab4a1bcc5e844abaaee5004b5b85410ef212acba8482390462f2c46797510d5231ec4b9c6f3260524fe0ef858e919f0e2c411876918f20e3c5988bcb00fa168c46787b50f52193463e893f18ce16dc561493f98861d8c2918c6f0dea39c409f8ac2904701f42d188cf0f6a1ea43268769071e0e2c3d7828712e60554a15858f01e6077c0f0859f3082448449f8aa11046148c53d4823904605fcab1992506c63bda550c7792ea24fec9a68457268e1a34c59835e927f2ae42d785ad222224fc61f4a8982fe0514bf24a818e1e4dd253dc41722021ecc9d549738f6a1ea42d1864d0b1e2b140ef85af0b5a167c6428c69127f115cba848cf80fa1da41c7838b0f520a1c30588cf158a31e42d785ad190a31a4ba897170d523204a6a8c82919f233c6218bcb16622b0c0bf813f095d233e3d488cf14f62c8458385ad235252bc59692092e2e219c59a8b3712021944c7d48cf8f52233c55c85af0b5a444461f97512e2e1aa462394d51891233e29b817f0bba23744709163129a233cc9885af2fd62a8a467d7eb154616b45e397172a022f4a411cb390b562cb23dcc17f22ad094688097b10b3908560a28c5883032eb458c8145181d04c603192c081af024c2ec84ef01b101f63b4838f07161ed43d787a9050e01f409896b7280205448228a5f006a00bc0928129024e035c7a7818100d655dcb5b85410c9a3e8c310861f21e6528c93383ad285203e40888e971f2a3e2c6ea82cf03ae00f416a8fa1299e1274987853f2a92139c7d58f9d26a2107206bc13128020e3cb5b815102520494017803514be411403e87690f6a1ea487981810c9a188430f94292946044406b82150a82587433f9426842b193430f94012d6e054409280352aee150499d97bf24f21e041b182512f59035e1c782870ed201f40989401208a43cc3d487b52d6e054409281810c9a187c310926707160eb43dc803514be00bca518111285204a4abb85410c52647406b82151046533c24e930f06ea10743598dc52126430c82b8ee91cae4324167803d2a910dd6329961c842b1c441ba942681af03e43d9848101ae4c4c38886e12c39035e06b8ee51dd21c9476040d7842a035c71888cf094224743fb88c30a36111438590c8919f423c16790509047413c85f871d2175085610a87b983a607447b543758f5e4d443884215842a393470987251cad0856034803d05aa414413290c2830343e41ce4131830201f43b4838f02aa0854310861f026201cc2c883751e6e01bc1c5838f03363be4039828721e618fc0fa912924ce0eb47a080f9022e36cca2a800709ce3c5401e81d3059e0b5429f87b91e7d0dd61c5838f03360554879926710460eb4a2a42b9927e2b740a28aa882630e2c1c782150c42)))) (q (q (ReplayFast.packedGroup 6 0x514aaa4ab195620e22401c45f32e61a3401c880301c2092a597d1212ea9293e04e8a4e965b024c9394b2b83ce0dec6f54b2981be03cc2984b1fa2c25b2c9ed4b198ece4c7255ccab922412c5e038805331592c5602b8404962715242cd4b0b83c205f49dd98489607431438d905095df0ea4b54939695c7450c9644ac3861240c255fc0950596476255dc11b0a612abe5c38b9691575504455981a955b1d443ab80771472171c2ce469f8ea21d5434f4aa9955232ec37e8baa95531bec37c8b92954308a435f8d70953f1bd449a4a878926005253dc17d241929de35f930294470c14577486d90da0ed24e9c75f258925ce0f4819a8fb345b49ec47b9860a1d7c37996928ed30e549054723860a597a366c6f32e511b0e3b790988cbf144c39746158e423cea293c5c302a912ae87b9852894b40f401d865b296901f61c7807d03f10f368d48ac286e31db435b878685ab0e5c15142159fae40cc1299004842703fc16a4181814206a203ec38f079a12ac0c0807d042604e4a0095ab042a0e5451b88f70ede0e541b897448737141424d421582725004bbb421383020f3403e84ab0ed20e3c10a96ff17f62c5c0bf91fd10f620e4109421583020f3403e86c901570e54c63407d83020e2c3d487b500fa168c05584ab079a0854252839b28021504abb932b0c160e648c99195128e218c35d961717810e6e1e68181071e0e640aa839a894b578c5e2439b89560e2c10a80ab07520d8478c421587160f342558181071e04e4a0095ab07321dcc10a839b0f7e0eac4a3894f11ee2234390974c87370e641b8928e842b2f1410a8b2a86e31c4cc634181895602ac1e6807d0ed20e3c1c58371073604e4a00818087370f34055838b071e1da403e84ab06e22eb460b876b0ec61b0c1cd82a3251e1c4c3df439b8ed20e2c055838f00fa0f34255837118221ea43da85a30f662eb458c8c170a4e129430a86130736642c1dd8885110e218c32f439b87162eb460b8763073624bc3d0872124290e6e1c58bad182e0e3c58c883b10d606b4197839b124a098490a439b8716274c023839b050e03f429f8bad0ec61f62252c6c3094a551a361c94f0d864a32252c64d094a221449283bb0e364852252c7050ec620cc43188db11ee06b419580a10e82176c24084a5181a4dd4373852325c66184af74527879a02ac1c5838f0ed201f42558371182e182c29393ef124a0e2c5d6876311ee1bcc60f46c38ec6251c4a4886311ee197e493832f242a197c60f4527a3d246548c9894f111a1c841d94371872e1ecc1b88139280256ac29386c3163e0a8c3b597450e264a3a361c1451856163e0bf98f48a4f04e4a008bb7175e16bc54f4371872e5bfc5d88b03176e05fc8cb876b1062435c8b491f10f7e0dc49fe87050e8209ac2f084810dd512ae055941086df1884c9c43179b5605d477942a3876a0946915921484272fec8cb8b1681570e3c3b4807d079a02ac109836f04a25ddc18b860b072e0a8a18bc38f00fa168c3da87a9062d094605583cd071e1da403e821306de168c3da87a904a2182c18bc58f02da0784c20992484a30e5c2938251095616bc18b8b0c84a32fec1288b168a4f0e5c904886110c6435c44287c324761c5cb83436f8f02168c2a096b7280204e40a8812524f2166c30596ff072e0dbc55784ab94ee1ee4554436f872e0c5c58b85b7232a2c2435d86b1082e300a18bc39704a22fec151d4fb232509461cb817f232e20c486b91f12471084e03e85a3071e1ed43d782132d6e5004585802f02a1084e1c7838b0ed21ea43d787b500fa168c128860b2ea202ac1e6839705460c5c1b78527042612aa293c2ab0b5a589c5ef436f879a0e3c3d487af0f6a01f42d182510c1602ac1cb97a7110a220c43a90d70f861f04382873b06de09acbce4317872e1aa45538317255e2aaa18bc31714fe4b945424317954e0c5c57492e515b90c5e18b817f327a42b4379887729724f82151c3970f525c5c15185270d86589c55646c3872e0c5cb138a8715e61bccc884527ac4e2b8a151c7a92e2e0e5c0aa87af0f6a168c12886210c3e5d4415182ab09570e5c182962715de2d3a155d62717e10a8e1cb860b0d521d8410982a3251e050498f90f3220e0eb438887231e210a8e58a94d51625084e0a196fe81570e3c1c586c32ea21aa40558b0512e62c9a055c38f07161ebc3da807d0b461b0c53d8b0b079a02ac5dd83050ec20eec44288f70de62f02055c3cd07160e3c3d486c30f5e1ed403e85a32ea229ec58587d104a2188430f81550f6602ac15182ab0426149c26e90f309562aec35487110d9e1a141fe87d7189e208c98145278f521ebc3da85a315410946550864c84271da437182a3071e1b0c3d787b500fa168c53d8b0b02aa4fec3c087b30c42084c128875706261d542ce915900ee0f3c3668a2284a31da436193fb04260e2c31093cf00fa168c12886e305460e3c3d787b514f62c2c0aa8781079a0d7413b80750a4e2aee3b1952314464b1a109c7810f5e162c1a097c081571ea436193fb0f0201f42d18769071e1ed43d78abb1652084c30f82510156124455f858b06821d643299394957f1ea43da838f00fa168c36193fb0426187c3108a7b0f021da42ce955d0eae504c0fa80dd071e43cc9338781071e0e2c3da87af0f664c7c879919d09c20eb438882bd157e) (q (ReplayFast.packedGroup 6 0x39fc0084231822e56720dec11b24e9059e8938d9681db0ef41f340eb84a6339206ecdf91bce094c7084075a2825392039c23d0d6a4052038c7010dd100ae7808da704aa3bf2014c3052bc10076014802b246a0072033c5f927350076a76801d00e2019c6f489af29ee384a033c06704b253dc1184067803a03b403a8fb5220e26bc7fb401d803a03b4a76910700ce08c412c825f1ea1019e07694ed220e01d4039807100ce36f403bcdbb04a636e2033c0ed01d653b44a9910701ba07d40df81af0342540c00e82b300ee01d4038806702ce37bc6fb8dc91b1e3d4418182f90126074495287ed1152139c4ea863f2a3d059e07680eb29da254c88380dd03ea06fc0d7802900e225741298dcb02ce0cc419a940f1c11059e09181d100e201dc70681bd02ce1a5c409881b1462478445294391c2e1b8c6ed82071c01257607694ed220e0acc03883051bb9254e00e80ed00e601c4a88895d220e254c129951892bb05dc0ba82551dd9254e03980712a2908c600e8075046205d47e682551fed08c603a80731eaa09547ac402d9bb63a8c0ba8e7a805701d403880ed01ba0c3ca768dd8803b03b406e807500e20074015802d061e254c6ec87010461254e4e6895d05661b3c4b589530726589a4a9c02d0e02254a016c95d139a27741c9802d12a727344b3802912ba0acc07680dd00ee01d40398071003a00ac4a9830704620bf41128dd91f5a1e543c686cf2fde53e24eec9cd12ce00a44ae82b301da037403a807300e2007401589dd12a60c1c11882fd044a37647d68fc30d521e34367896b29f2507c19e88fd262927764e6895d005b1d9403b807300fa172cbfc946f0ef21674a8187c521fa437c01649db871a55824ecc4e70815275603b807500e237f42798df6939b0da401449b7aaba1a8a4d7c07500e2097c1298dfa92df23f4431966513511b0e18a86c292af0e3c05c8703058d2006063808281df4bfcb914029805226dc07782b32a06171c03b807500e625bca02955d0c163c1c4b586b1232a0e4c1cc835312ad00a64db807300e200a400e89af0aa6055c40085c72a0526be4db80ef056603ac06e807300e226bc4e68a550b8620040fe81f5027207040d796ff13fe2754556939693ab01d403983532c920e4cb138a70935f0acc4ed89b701da03ac06e807500e607f42e689af06620ebc4ea980f1ec9275607680eb135e0cc41d78071056601d44ec81751c320cd46f849af81d603740fa807300e226dc0fe85cd100206bc0e08139056601dc4ee89af2dfe27549cb87570ea2495a4eed7fb2cf25d824edc07500e601c4014801d02ae20043b585a322e656bc49789dd111a46141a949d980e60e647b049b793b20f6c0778a39037a0acc07580dd12ba07f450f89ed13b626dc50285a32aed287e0de8a290b5e28b450f89da945b01d403983532ff60e4c0de807700ea0ed4a5d88870d52249cbe491730eda28d250fc9b7140b434c497888d2a7e0eec10f82f5143d27b60398077140927664ec807301d6037403b81fd13da28163c0927893db03ac4ec80dd03fa2574039807515e201dc0389507100218ec9fa49e58ad25de24ecc9d9037a276c159807300e2257440081392bc626da4ecc0ef147206f44ed876f0566168c8b9892f111a249446380eb01ba07f40fa863b13b228a46ff8a2d278e5e9c4f649d981d603742e081fc81df01d403980ef15e25fecb33976081df27640778a050d520acc0de8a2f0de62794afb894b0fba5b524f2c07700ea1c14383961914692766b1b80ef940a1b3c07680ef0e2203741878f0913ca1c1c4ec90369e130acc07680eb075e03741878399060a40aa502d71301da03ac1d781bd145e3c240de89db146a1aac5024f0980ee01d43bb9508856703b406e801d00560c3c11982b3143f01d403894ee942b1944b664a0580ea01cc7b342b3942a287c1598a04943f01dc03994052aba182ca868f09300d285650285c71429286e12f8dfa942b281403b8073280a55743058f09143e5d443e297170d52286ca6a8a149e133c1caf88a1a9e0f01dc03a954f2be61aa4a744ef98ca21aac3324ef785060e1a77ac0612db13bce13e93df070a1d5418e81ef24de4eb2775c75f2bbd3ba63ac837f30ed329e6538e512ee642d2773c7550ea21d5c35196f12e4d3b9637386ed05d661da653cca72f263912626c5170a263132769cfc10f2a3f32761d13306561d049d745758c0e15d2760c6f529153a86250891c9d2f61acc5a4e938e321c9482c4e838136569a738c7a30f5a1932718c6bf2ab537ae669860d19ad37562808fe285130a247504dc580fa0b1a6d5c425322d31f685590b90842430a009d91b0026545a63cc5eb10592ac604880971d25179e2f385032f6120b64168ab121b931becc0816098d31b2481a4c6787160e02623c7810b3a55743ab8c4698b31afc65d4c4989ca128428d9233014d310e1de8c42988f5b94b804c4380de13d48eb4c418aae01341f54c2b8aa2153c01d4c1fa1021c748194c178ea664fa608ce831eda3a142548f70981f1c0c4574c0d825655a2604c5f70f8a15243bc8619127e166a5efc1e30c992f563e29642975f2a049d54bad876214149d64b9780b608ca169c56902a9081e10382d304dd2e1e5c38e150e3a39425c3c7190e3638425a7c7010cb609ec3744b39871609f495c4b378ec6) (ReplayFast.packedGroup 6 0x631a7e3c3151f8e42628abc13f065e097c0bd515392ae08c451a514d88da1b5a89fc5c120fd44ce655851319890f36ae783cca05709648154dbdaa863c441a74b09845208945b04a4f9b7a293c584512fa1e6385a78ec0f51e39436e07d90da869b1d441a64c098b9230221cec5c10739449e07d95fca11315948444ef98de63be2502c38b140944962fd937ea243046499c4ab181262ac2888c5452e69443e3b1968a926324c437450fb8ebe1f521d0c0af07410f5601b83d483db1de40f64f4981323d2278ec0e91e39437e35f95dca1b7012499a50c583aa60fa7b2c5491ec9161e3b78586a17f0bd48874ef182ee3bc2739c5491ce5058e0ea8162901305dc4044f29ad5a3ca2850c3cb00c2101256bc3e307c22b5a749c77d082e15042e1975280cb02d40324b03806e106c850486f9d262c0a2e3c3db10dd0fae2e383eaa1771e943d482be896b028425a431185620c421f5c5490c3258fa00dc01b11320faa857c5ff215d3d867b081751c313b9e44696309d6f1dbc3b68c3a832b065477385f30eae3ada773c1950be91d2e3a58ee68b4f651c2d350b98c0e42be3be84170b86150496a9730a143152cba949b78efa105c4db503ba0760afa19cc78306712c663818b1893e727cca908e33086e3902849c76b0f7d42362db85ab15c141d6a219074a11304acbbc507584960b8415f5067823214ba822d04502a10dbe2a085c106dd413e70785c30bf2413c2cd5059977e0e5c5e747fda8861ff2827c1ef2de941163c097d4a07b079c961503bac6a0b0a81ac2e130fd169e57685a715c140a61f88f0ca04f1be447b502384fa527a80ad7cf103118962a4862492771adc49d4fdd8b8652227a8c3f91ea211fa7bbd899007515ce02985729ea3014c2b84ef385ea2e5a64cc3a3074a03da1a6c757069a1682636c07d05892e5e15f8b970585311e28582e501ed30960b58c4687df0fbc26b4c0b82ba05e250ed203143a48ea5c5c2452f911c7e16783488c2b1c7c30a4b2f87165fda517c34f2a86018cc9147218a963d4219cc0ab145e2cbc35986bb165e31ac5ee83990e260c54354875d0672302a389c7210e265a7a19cc5a306712cbe5978c6b073248541d5892f0e0a1c1c4468ca32e9a60341808b88945f308c5178a76947b0e7cbee860d02fe44fa2b6c5c12aed0d8e2ff854128021704a1f433b89321b9a055c33b015632946128c510ebe1bcc1b18b3f147232742b6893486c738c41b1456d873e435c8f8917d0c163f74c314363867602ac6128c5118da0d8c3b48c9c86c702ac63683a918a230941cf836320c21b4464c833b0a821df40558be1194a28f43b394010b825adcabb8139029a15b477983db202e0c9c1088f7717151da6bb487690c163f760be954a993332843069768815738c453b80aa947305fcc96433b86762f846128ca519321bccb7d8ad486770cec64b98bf14ed0cee19d86bb14ee0cee51c8c2317ba0e7c7ee833b18153f765ee918f02862b4a605d6950e26436a51ccc4f181628e4597c6f3262d29de37995a490df182453b433bb18262fa19cc77311ee47ac43789470c160ce419d87bf047205743828b2e987f1c3438780f698335e7c60c979f073e30fa7ebc2c322622e5a7e1d5eb06b93eb63af945a9f574d344a248d991b217827d4c6ff1631331e09b8cc700753e8607180f303e93e7637a86f319213e6e111822517b93b167cd8f9d0942127c7624f9da0ce12a4764416782ce55ac24f84a91b353e6e7659075094641a27cad7c303993e2e1158d708adf1afc7e8456d8c0e1d9c2b7856d029e5dec200466b845648f433588869eef087451a4f71acc6255a51ac38f146902ae6278ca518d602ac61141eb83d616827b6d2a3057d29f69b7984c947328e46284a4f9b7a29f200ec01d149d3a0e00e8e82988f00746234c2b803a30aa60bc01d182d129600e84a49ed700748c14aef803a2bba7b3c01d2b093d9600e93fe9eb30074abd491f803a247a73bc01d1ced3d5600e952e9ea30074b9c4a73803a29ca7a7c01d306d004600e8010866f007419b4f49803a63e279fc01d2f413cee00e97cc9e6f0074bf44f29803a5ad2792c01d239d3c7600e982e9e3300749c54f17803a56ca788c01d20453c3e00e94b29e1b0074bc34f09803a40f2292c01d0a493c1e00e96a89e030074b464ef3803a54ca776c01d29593a8e00e94289cff00749de4e7b803a50b270bc01d24cd380600e93be9bfb00749444def803a44926edc01d2515372e00e929c81ef007407b403b803a00ea2a3c01d0a8d365e37d8d969b9308acb23923c9b7b05140a08aa49b770f945664db992ba4eb26cbc22b166d2e1637d8b8495e304fca9a4aad876609ac17a949e94ef0e3c05c936b039a1204b4e4a718ca65f6252ac6f314ed28e635d8c4e946b1c0c05c82c4945f1aec6124a2da15e42842ec8f9a945347c454f4a1f87163bca502c27d2cf60ec24ffc01d071a064ca3184992d5d27764ee837d2c5d27b628592a893bb1bfc24983a70dd6194c97349cda7b63fa43a989cc93ab2444b6949cd8bf6124c1d3935f0be516561f28594935f0074615983b007525ae4ae875892cf51a44aec01d256d254e91e96ed2da5246648c94e68d2f461c319433583ba06bc0fa430387e64c0217cce69037e05440aa812b23410ace00e8701167209f41d886eb0eaa))) (q (ReplayFast.packedGroup 6 0x1dfcb9884170b86053c7b386a3048a3cea4cbc27b132d09e613c98a4981f1bcc39743f7816e0fdc6074f3ba0523ceaa15c057080550a630480b52b6950563298c3f2d85448e30480b52b6102be37f91230dce4cb4057801ca56f4adc3735413892200ea4f6c38d27fe1d4c4f649978bfa55944cb540f89f65792a02d3e11ed54ffe249960e93db18242498e5f1fd2064c0ca89eca7c300e4ae153d5843e0e4c923866693ff181c0c989ff029e3bd403353c9a6de05bc1929800a757304472f887d0e0a4eaa9dfc38b04fa41546df8545013202dc7838f29233204329dec32f06264ebe10f938aa73736fc9c580b71e0d378e05b8402996b09d407b4c53816e0fdca5449cd8e0a6032389d8a11bc652821d7c493076228143a989cc85ab09f4c06870f075d06069cd95a117ce1c4c36495a1273631d45a2876b2b4a0b54ae286f118a60c740c082fd17211c4ead0939b18ea2d143898cb5184e58e465595e32ed256bc09c860d0b4650246584713a73656845f395a1273631d45a28713184e1b2490a90b118a60c74497888d124a218c9d7832f04464e2c5c84713a75e5b1c38986c2a75f04e40a2940119554eae4a795f6a7371bd4a39539580fa0e42151c26b2e9506061c5876b242a0a8cae2892507260bd441994e1058e05f40c0538ba732593482a4663828a0cbc3319628a42f1c14bce51118ca63cfa39bc3e50e6d43ee38386aea09f175c8804f4984d65e02743c70127891cde3ae90fb0e6e516a3bac6f30ee936ee56d8ae107be2b4a56bcad71b751dd637a8be68d5f1abc3ba4cc78bfa3a1a2a2c659242d0c0e2a2830293bb150482749afa222331a06bc1d501ad0e8630483a085f3016417c4997932e26ba4e6c9dd13992a863798aa08fa306843e842b983420ae2086c10d1e914e162d58784a6ff5b14655536d87622eb424d478b8b6a1e2c49688f532254c563649314a6bf4d7c90a536ba8fa54e29afd6611249265e04d809f0be5264e4c98397132d4caea3485431e7d0d36346834c9bef4cac83a4c4981fe3122256cec1095a378e38297fe899f133c6fb8de2a6a309141ae50638ea6418a9a6c6070042053c7ca50458a824f9cc4c8a5f20894d1e3ae990c848309048ce53398f8e4d3a3c2c14528ce564c3c2465f8dea197a99ac51117ae2f6a5c7c6f50dee2e3a7e3c76f1f8d4caea2182411ed94c7605680b3187e0cea7e1cfc329c14c5ea2196d6a62b1dac9069222a62317dc2f8488183b222027fbc25d1fed24c613d89308f6b445c3da4a3194623e0297fc09d0132036c07394608f6b1ed43d9929330dd478e94991550585081e8f18206a5cf294ca6c86ea9bef133c6fb82531c192e0e1828b829cf339e4b60431180b60c42972c6f519692e3637b86f517192e0e17f8b82a5c71bd43798c74982f1d5460b49199232644a967c305249533262918f20996f33241f28cb6a53b1bcc94e52c78dee5b7a962d71b0fa94b0617892c0a5871c144a151cf8dd21bac32c849aa093473c8244e5d92ba397401d52c1ac165f2c2f8433b9f6a02744ae833b00754ade28593aa9823648460890cea53b1bdc5d2528d8dee1bcc5bf528b8df21e8291fc6532d853696b8e8c7e982309ac0be923e875f0e0494483ae82cf36940b3817118214a261c081e7070d49ce2b49272a4f3294c96d86e6a4eb1bdc3798baa9b772b3c6dd8ad2a4e729e48cb46d98cb61b62933c6f70de62a6a930d61b09bd1b664ae86d9013a3ed2743ce87185617c292bc1930bfa153c24c85f4a4730784c24519981ea5842851c6591cbb397490b509781c2038c38846d992ba1b8436c80e7227536ae3b987bf2ae22522648d8c53186568a63ecc7d2cfa46648538429213531f66d58c7c970b2e1464886fd171136ae6d590a30856425a8ccc435084642d2865c6ff265a46643734ca1a19632827b0cf6120bd444e29186ff222548ce37a86f319751e6e3e2879aa4571bd4bf941eb8ea21d5c0f781eaa27719647da913b0e21485e248932c8c47125c311520d8dee1bd43798b90a4171d443ab9216a3fb414c80d82531fcd3ef698887209eab47f42cd4f3d8efa3d543534f2d89fa14b2725c255203137a61e38086953b1764725443b953a37a4223843b088238da390c653122e1c8401d4da59e7a3ef47964da39b46094c6d24a9d9bd22a7421e84351ca12a7671e8443214d2a465488b9d0b5a2a728fec0f3236947ae01b8402a3d330fc53851d789f614c26f4cde923ae10dc21c8e56a3af393421f90c29943324c2898ca0a0932b342898ad092cb259482451cf8a2e144456c51a1a34237c28d4c063080119d630284de8ce740140ba8f5a8ce319c4339867520e519c67ff86712015412683790491c4146867ff842d2005467603f86e8892b1254373519985d60a12855cfb5220601fc32c913a8c7b18f40554fb58dd21bac04f895c9bd342ac85184451c71286e50d951d1bd209647e64a1b9fee286c7da519780c2100a8cacfaf1d520a347f65193a4c207da653c03f007a001a4f9c9f3194d4326a9b91932a9a387a4b2c9651c3e10a470e496588622592437c86f2192415c38e90c2a32754b42108e1a86b35eac1ac5187908e09a28c1c6332e0605ea476c8ed0f0d43ee3c3892721f537fe6ff81390b8d45f604e80990589166698785990ad945c60818082a2db2234a4e51658732) (q (ReplayFast.packedGroup 6 0x3ff433784670da9254608c9003022e3fbc06f80e101c6385c75481111be2481417f99031d41214e08c9003200e48149b48fff02163aa408881171be23fbc01e87fd2002508417b8c488ffb04446f881171fde569408c900309d2481407c87fd0a3622fc3f7957712391ff608b8fef022202440378119200613a490280f901c6037c06d8d3d093a12a437186df1ffa3fb41e494cf05961ff48f08853249a5314a7781d51eb6018c7bf812d1c5d1ff614582cb00de09bc532820100323ebc7a789510ffa07540ec8f7f025a3d6aae0d1d532ad4da69b495a6ab2704446f854318b0a40129b4c11920061c74392900b20121a1484b4b2d8232400c80384e9240a03e40488b2d1eb601ac0ec9592965b024408c9003200e13a407c80e301c2036c08893691be23fbc034942120020f3cae18b2d06923dfc7fd812d1be200f47f792050232400c07c80db286e53bcae297230fca1fbca18871d2b8157160968d3d26de1e042c2858d200a3dac0bb8f02ab87481408c900301f222f428d871d286e5706254900b04da3ff2a10cdf1007a01a47f780910232400c274920501f203842508c490a360a1c14588bd29de3fb4596834928423dfc1be8ffaab2722a406c88bd0bae146c24e84a12b2556d67f795b38e3a402a902c1192006481480484451be2044cad8c7251fdd564e8809000a40b564c08c80e32b4a1a140889204ab4b5694ad3c1171fdd569680581192b471c74801559d8e3a3fbaac9c41f0232400c8d08fff08425f6c7fe5591878e465aac7c287051608b47f655858b223ffaabdd2432aef0a2c3718fecaae753ac7bf5431814e029414581a128623fb297dc5811eb548166f89003234210e499d8ffc91771d7c45d4d199a321eda151c85705461ba2608c395240a30424eac6ab13a9397e16787289b9702e4a5492fb09261c0c72f8b4f0dd61d4c3aa87470e9a09dcb178dcb14e601ea9c8c1cd04d64e429a1c19304fa4d0aa45c39510c1411e3ca9046a5f706442a8962e8ccb199c332821f29153f460f19328932f1c041c782c7259602cc4cb4bd986024bea59dc22f06123f42527ca4f159e2cec09f8bd8826f3e848798e83253204daab8cf092289372e304834f1b9617ba66cc17d29c5301e66c8a55180d55ae8b1888b065e0a441dd5343943e4d0a983d5731f7e1baa556c763251d29ee3d2838f015a632a430ca7b02724824430886323e22214556930694f7182405c838f14f60732ab3c39701725e9c442886310ea4824afa97fc9d871d8476151238e0614948918dbcaacb1dcc1cf9688a8ab1504a2a99368b0f56845a68c2d0b0e2fbaab1cc212b42650280cd01920a2096472655618d0e0bbca1e555d8bd66112aadc3bf09463b6cb9280a4a9471d7ca51543f979e0c045b34561a87e3012201c561080528563b68a152c554c8e04a9322aaab17648624b0196022db2aa7c22f2a9234da2a3c14f0a8d5526aa4988717555536ad09549845262eaaa3c6f72dcd55063d09657244554e63318a36aa6f180c9b286192f1a12e432655358c0e07b2a99c863118e54ca331c8c710c6198cc45521f8d6a0bfc11e921f2d2d54ce19587412cb9275694089d490b34f849b6429784520a5c42c916311fe5a8ca97c73f135154b6182952ca6a31d7c3b18bdc8e9f1d5c3a79350aa5b0bfc5bf552183820e42a8fc7510eae43241a085a09fe30e2c13e93189e1f0d7c3bd8368994f329c0414e2f9e1e05ba704c759226204cc7a74df39c5e37cc132825d1fe137ce704825b1be55476037809709da47629ffc7812fdd4b163f891d5078619bc3694af78f4a2bda584cb0917a2088c5bf52479732088c5f749ed8de64b12057c0af13d93fa69ef875507613d2639f8f49248d065697997bc815f0e342fe86ff09264ffc7f481950e921d4c87e80aeaa331af41f08ec1292e19b2a8bc7632aa92aee03e8abb058d544620b877d25a9543ea8797432a4d2afe492892311b6435c38947fd81fa2afa120d44304821ff2a87c4e5093e250273cc37b237112ee408889b09e664146db42bb857639e225cc4b909752a3e17f8a8e9ddf534c84b95c10e21136e0bb84db02ea3bba5bcc30505fe2de26e0c27705890c5ebbf831702ee05cc6e054bba9760732a86d2592651541e12d8e12a3d700848f549538e0e254aa81c3d7093553eea6995e48f371dec3cd54f99d8e36542168ecaa9ef01a40378e1ca9e71ea43d394ed839a0774c2454e99ffe13cc80354e78d920eaa2b9c089221215caa70d3cf237a0b0aa6cc5030c4d53561628231058d531ea5e84d8a2f318348bc946a90cb2194a0554bb83ba4ca28afc7070ee2182c8af486590ca51aaa37c78128dd24163b88904a9670c84ae5419d8bf6124c0ce54af80b6594a299c60d0a65512637b86b50e0e5124b73496d92da5402a56c60d1935528e3b0876317dd528678884dca1575ee48554b9daf9e1672580cb9d028a2c02732c5371cc9522e51a895707b60b7c99e95429f5b511439e8faca91314d4c77547f845208945b25261a4c214a280ac77b0eca40541a94a8b844a08a4545547d82fe5ff2a37c3212fa5516e2e1945b1e75518e303814f1dea625aa30c48d2835516e0a783f9312d1e7e3cf8ef8a8ab05ac252543f8d56301aa1cc31d27312ae632c8ab8a85b1c149ba50299f6a1bb428283369ecf636407642458c0e) (ReplayFast.packedGroup 6 0xc2c053822d1ffa205c6f88fef06fe40041e4943700c6119c11784012b2a527a1bfc30b03423aa4053822d1ffa205c6f88fef01fe4e043f8871d15664754805846704da1b547ff866f24d10c2e053822d1ffa205c6f88fef0a1a1c74392900b201209b48d0830b08ce0dfc7ad817124e63c0a1bfc467014e077c0fb836d1e061704527436d824a2792185c0a7102e37c4802867302ee6274781422d814e08b420f8439011637c2116cea9045a0db4a2c82f71be212a4185828726c21fdc46189410c525432185d3271ff60bdc6f8806901fe0244053837f03424c143f6888f0616498c16482df11520d240eb81d3200e5e147ad8f7f200204b463c936e86ff4c9c7fd82f71be201a425480ff0122029c1bf88bf117a227c18582c911520d240eb81d3200e5e147ad8f7f303240021bfc9410c52464a1b6c22d1be23aa47f7837f112a08b46f88fef1d520dfca1b91d5095201241ed850d06da027404f8fed2002136414583bf144e5dac62483e71ffe16a422d900486ff12a43f888ad123a1c74145900b1fda1b8c49e900086db3fbc6f883db23aa50dca77836d1e06017c1bf976b1ffe0fa42c6858529b90fa669e86730e3a402ca8d854b0b0650121bfcf03006e0494339871d2016546cbb58ffe86db05dc0b890051eb65dac2c28ffe845b3aa4116801f00aa014c7d78f0306da40243308117312612a402482f706fe0fa47ff889508ba0fb42ab900487d312a407f87f111824c1428d81a1034618a441e8f7e86ff12a402483bd07d20dee9b4889086db029c045847308be40145258ffe869720740bd42f789d613a48058f19200d08b6053911880374554a198faf1fda013c33082050035086e254928484274a4c7544117814e022a069c091050a1b8c143900b01460b748ef40a78696401c11680e301be038470b81171d523fbc1098f0305ee20a4053828705160dec7f68f7f03aa086c14281a302424b72053c2f70fe2037c07080e31c2e3aa40888df1007a034c08c900301f24d8475080a71ffa400424e94ce85ef084c78180df01c2038c70b8ea9022237c41a59007240a47543f3972302e205dc7ad90050b0a3ffc4a8981b0ff9084e116821305ee084411942f78222045ca774213822e04441b640d38bae034c1098f7f02163aa40d18f030222045c17b836d80be53ba17bc22d0bae034c1098f7f02163aa40d18f0302520d2caa592ea84270db4ad3822d01a6068409980df032e0dfc7f68b2b1ff60b641a5900703b60bd414595930232400c1a5900709d208b43aa87510eae03e469e807900d200f4109853f29de40042548e091ff9034e08c90030696401c27480f902163aa40488111022e37c47f78069007a034c3158951200a3ffc42985851eb60bdcc3c8f7f06f6239c0518ffb0e3e1fb217bc03d00d2024441587f3252a0bdc05148e7822e3fbc0888df1045a4814595837b035e24e40b88f0290a70d2c4a88fff200e0464801862b200a07642c28f5a81a7045c088810b1d520d2c803885301a62cb4a108fff0ffb1ff4800485381f20464801834b200e13a40858ea9022237c408b8fef0c2e00f447387ef05fe028a2f3c4a92e564c122c5d0050bce19ca1bdc22d0eaa1d443ab80e11a7a0a1c145837a86970464801858b1ffa214c0888df131921f8c44d8811111e5dac7ff85911eb60d2c9648ffb1efe633c78189af9cda175c2f595272001214e088858b1ffa04648018df110a63ffcbb5889d0fde038c06f80e11c2e3aa425489ae90a715f42c8867286f73ba47f6434b845a481407180df01c2385c75497230fc620441a58f5b25923dfc1bd960a869708b41a5812f2661162e07180e101b60444751858a8bcf05dc9b78f03063a4d8a2c5c22d29de084476b4403a22e4012116c22d06db042c754422d822237c4201900510a60464801822d1ffa0db43398a4b2b090db61168ffd06da036c071885301c23a8c7f781111be2481408c90032e46490c3f1828b111e3fb438e900b0dc65e14800422d86da036c071885301c23a8c7f781111be248142c59243050e0a3c1458faf1fda018c116459389ca40022c5c0db01c6214c0708ea3022237c420190051a7a19cc0bb8f03024a164c2c583cb097f3daca77436d81b6038c42980e11d463fbc08c90032b66127442981192006128480084a91ffa0f24aae8f7f30e6179c25f80db01c603847518fef022237c420192051a7a1b8c36f8fed05960a2c1b6827110a21f9ca1b972329de19cc9b380df01b601840928e2e86db0dac1b692c11ff5100e088810b1d523eac7ff8853240a038c06f80e101b634f46f8863b1d463fbc8d4924d29de53147fe84032002189c2eb88aaa98b046480189af0aff15fc3f849af81b6038c0708ea31fde0bfc48e457fa3aa5daa201c3c908ce18ec031965b1cfa100c20094eb0b0215fc4d751a981b6038c42980e102163a8c7f78df11d520464801849d094212a48008ffd079250dc8d494eea6d3226cbb54fab8afa214e08c900301c634f480388530c56401408b8fef12a23ffc926845b0b0615e47d5524d8232400c8f0c7252011254608c9003200e144c4a851a988ce46a24a8c9512002037c07080e30232400c70b8ea9022e3fbc8f0828b1fda1b8cad951e181be038407181192006385c75481111be2045c7f7862b200a13a4902891d0fe24754a1b976b0822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x581cbbc8ffd2ab6400425c8f2085431914325863f0ada15042658f1d286908c60728df1039e19cc80281771e06486c09281df001a400c05382d30a420a84118809b035e32640cb423184623fbc0728df1039e19cc0ef800d20060b4c29080a7054239fc7f682cb0c7e401c314900502ee3c0c00d8ea901f601a47bf93bb01ae40041ea8cc88543003480182d30c7e401c291862904623fbc0728df1039e19cc80281771e06486c09281df00363aa407d80691ff650741aa9783059e0a82169c0e51be2073c053935d0ce50aeebbc8ffc846303946f881cf0ce6077c0069003014e08c4291852110fe4c9c00690030c7e401c31480e51be2073c339900502ee3c0c90d812503be006c75480fb00d23feca0e83552f060b64150c58b262244047bf80d7200108c60728df1039e561c33941cf80363aa40728df101f601a4048800d2006029c323823103ee4ab40e781e11ff60aec20f846d08aa11848048fff29d23ff41de840b23aa476416782d91fde0a84bc542bb814e0034801864704622ca40fb4231801a400c323801b1d5203946f8803d01f6029c0d082310a6214a427184fb09f212747ff9001014a0f0415bc7ed111e1212118c00d200611b432380e51be250dca868fee81cb00348019353001a400c072863f200e401487b8ffd022e11c422c90091ffe608444e8893243a48b478197f51f5d0396072921d1e050396802817330aa3d6a00dc00d200603940df8f030036127405a84bd099a40047fe83bf046237c4a5e912b083e11648028fff09da604ca9488908463003480180e5037e3c0c0b881771eb65cdc802401b81ca06fc781801b1be205c47ad8177200a0034b9b900281a7402c3dd8ffa8037034c07281b11efe024c0df8f030242003480180a7297a014487b841f08de11c422c8ffd200a40247ff855700de0ef400d8fef0a5e13fc38d900a81a703940df8f03001a400c323900502ee034a072c00d2006029c9498df101ca07dc32390050ce605dc8a48f0281cb4a4c6f88069001a400cb598ffd039e07740f181e103be3dfc8038ffb1eb6024c0b88f0326b639a47f7849d097a04041679001077e13bc3fd8eda81a74a4c6f8400d814e034c07281f5001a4a4c0ef8f5b01a637c433981711e0608b62e0815481cb07e4069c00d014e06fc78180e51be205c47ad81df03fa00340df8f0301ca37c40bb9005038a071c0538d3d0c921edc0698ffd00ba4a1c26a82b729dd034e00681b11efe06fc78180e51be205dc802863b200e192431480d320021764a8740d3801a071c69e81c50f6e03946f88103037e3c0c0d88f7f024206840698fff09ce01bc26386dd05763fb4a7791c1264e3fea072d2930019034e0069293001a143469e8df101a6039478181bf00b208c48a48673045a294c3be865330d908c600680e51e06452400680e51e0606fc6f8867308b64024ad891e5310508b68d58059037e39a495592b081cb03946f840d3801a029c0698f0301cb05c40bb94311eb5034e0df81f503be0b4c339400d9d52034c0ee8f7f091200347ad822d1ffa37c433981711e0615a409181e11ff60c2c07282f700d603fc0aa81a1238208c47f64489845a3ff40b1c0a7102d034e0068f5b061608b47fe8ea9014e034c0b190050ce605cc6f88f03221247b4804841f08a612249d48ffa89133ffca4882f700d603fc04881d70912401c78c900b0ce25704cd144899ffe03fc31581c3091240041a9c4a12209070e38c900a82c708b47fe830b001a3d6c0358ea901fe029c69e91171be205c478193271ff607d49948335034207040e1863b0c923dfc3db9007024613a40b191c120021b747f640d3a64e0d4a006c1df045a3ff4053800d02de46d40108f0301a616148028177097f37c41f9c4530111034e75481df001a46d4781804526de3dfc0d1830b02de00bc17b802101fe14340538fff00de034c800937b083e02248d040d383be46d4781804526de3dfc0d1816f023a00d405383f31ff6074c8e08fed05be034c9e481f487e7077c0b7802f233239ea006c30b264e0fcc80494911d5208b47fe800d06fe0684781804528de077ca0e831f097e0f1c2c29571200a015c0bb8df0897f40247ff842b26f640047888f4f00ae620a243c2e50a0a4a621f9cea9045a3ff4185800d06fe0684781804501fe024428680a7221237c40348177200a16142bd85811ffe468480394e926f6400404f83c907e64c9c7fd957103b60b6403188a9232a121a1f9c1a11d523c0c02287811a7a0b7c10e83f3097e0df4bb644bf9ff626e40ed80d287e757ec0e686032b0d0dfe0ef80a703e90036a37830b045a3ff475480a700c20fcc884840106fe026c04e809f1efe3fb480092e91be200f407f850d270200343f8900b23aa09b47ff91a1303510066f8803d00c214341e483c720023ffc8d098e722a10fce1168ffd00c251bc1858ea920125244364837f00720f241e390011ffe0db48a89779094210ac4998f3b07e6324a1bfc061264e55c2185c22d1ffa3aa40538fef102e37c401e830b03420dfc802844302ee3c0c25f840123c112fe1ea83c720024dec7ff44018616029c1168ffd102e37c41bf900502ee3c0c339921b0f02049422181a11d5200f420084511ffe4dec8009089013e34f425f44019a7a465c2b294ef07d3515ca02437f814e08b47fe881729de) (ReplayFast.packedGroup 6 0x17cc41448980ea056c20f800d2d7e11546f88fff0036606c75488a11566620c8a0848923c90b4e7ad900100ea056c20f800d05a611647ff981b114245049648f7f035e00340ad841f00ea11647ff981b114245049648f7f01da566a169cf5b2002056c20f80ed001a37c425384b90fc6204496482d2897337c400697231566620c8f28ea8894f072c7fe800d0342436c0fdc1bf1d51072e03a815b083e00342308465089a37c47ff81fb1eb6072c800801b30363aa445096b3228212260db82ca839737c47ff900503960c2a15dc01b1d5107ee07682ba80eb07ec7fe900302b603b415d8f5b00ea139c2728fff2002114404f900905ee56c215dc061024a055a03ac1fb1ffa018407682bb1ffe01d40e88f7f035e566a15dc2bb200e078c0fd8ffd2006056c00680a708a2114c28390091be2524408180f70592129a03ac075200a400c0ad841f001a00041b687e3243a45c46f8436d91362044205801702c10aee076836d1eb604940fd82ba86db400c2748075200a18ac0fd8ffd02b60db46f8854b09110db603a815d0c1607ec7fe836d02b5122620f800d091212e47ff857388a240222a5c1d9001a204447292c90c2e3dfc2eb8e6c897318ac46886c90b79122608181d9000212ecabc436d88a6167a0fdc0a7091212e48038075200a400c0fd8f5b0c560f6c0ad841f01da0034964836d103645047ff88d70fd216f4c648df108be4024b96893a83f7029c0ef808503ee07ec6f844b9a43a12e2271d377259112e6053815b00ea0f6c25c8f5b200600346f898c90fc6204444789af059512e604298dc86db2b8cbb54231a44e620a03ad00302b6107c076800d014e08c47fe806108d2113c6f88fff06da4ab40a99115200e04747ad80751b6d0db68018df102063ffc00681a1037e06bc7548f7f007a5c8c3f187e5104a1fbc0529381093a40044f2836d023a3d6c0e884bb030a61d4803423184620cd690e8df0846303b40aa81fb801a06840df84b882b70034053815b1ffa07ecbf68df10462400cc6487e311362044bb58fff0b0a3d6c964848884630cd40ad8ffd014e5fb46f8804323ae3ffc11887e311364c3488694e8846300341184335814e5fb419a44d981da055225cd3371d510cd60fd815b1ffa029c19a949923ae400a1fac6d71c6240220fdc0ed03f62b7c80241fb87ea056c7fe800d014e442c80184e31be263243f1889b10225dac7ff85911eb6078c96481fb035e3dfa1fac0a728961e943d387a907ea5fb46f843f5a00e40140ad80a71a7a0fd4315900324c22ca402c81bf25a10fd6006900502b63ff421e8ad082c74124801415b82c6056a169d59b1efd072e00684cd096e3aa4072900082c703b48f5415baef203b600681cb200603b4802816309b22b441fa8fff09720f1c2b281cb2006152c6f880ed200a058c1698f5b09b200340538d3d0c56401c28381e32f52021c0ad8f7f259245043f497231d5206fc0fb415b80c2026c0d781271e02056a25cc54b1be2072c80180ed05a63d6c0068ffd213e63243f188110971152e0b184e3814e5fb226cc0a7086a110c7fe8df100c20222169c16301da40140e59003014e0b4c21a844108863ff48048df10aca15ac2b942d381da40140e5900302c60fd47ff8591200e18ac16944b9a59239b47bf44a7a37612267bf81af2b2d0fd607690050396400c05383f50c56401c0f181fc87eb03b480281cb200610a40b182d3801a2b420b1c163083e03b480281cb2006154c00680a71a7a4c3c1698fff07ea053c0a694f122120fc46f894e5228223542dc862b200e39a40f181af1d523dfc07292c920023d6c04f848912ce38ba1fac1cb01da058c1698fff261e107c80290030aa600340538e671d520fd47fe846b1be2539446a85b90c56401c0f181f687eb5dac02484a91ecd0b4e987841f2006154c00680a708be11446f88ffd213e53c402198c92202399c3f290011d8a224c169416381da072c0b196c912666214804416381da072c987816307e9122624d984501e612948da859e87eb4014801800d1ffa11fc84f84752202400424f8ad90c56401c0f194f12fa103b62e180ec86ab49146f842a18d561ac457a40ed8396400c07685c5054103b60e590030ad23ff419a8553001a029c56897ed1be2010cc6487e30fca204444980ed07ce3ffc00b857d0b0a401c30881611eb50cd6053842108723ffc0b28df0854315a47fe85a30272003425484a71d5252f46f88439154a56b456a41cfb192127c1df950b0fc9072e0e7852905420cd4800841f1ffa0efc2a9800d1c1e072c754804909460f9c448889911361facc0d97231ffe11646f84335839e0c2e053830a8543073c05382a1061713e429742a1854211946f881cf014e4bdc7ff8569200a400400680e51cd23aa216ccd0b0b750a8629481cf814e073c1508fff09f60fd46da42d3877e0f9a150c1cf1b6a073c802800d099a12dc754900121ee0a82165d2c91efd0a860728df0839f12742a9800d2d7e15a46f88ffd0086073c7ff949901da22643f58231ae46020c754810126b63fba0e7c455281d07068dd8f5a81cb10c400dc3c109da54acb91400d814e03946f881cf0ce6077c0fe800d2006073c0728df10ce640140bb8f0324361e0411880a7024a2c840e08d3d21fe0a840d08335277618fc803864b1efe006c754803d01f6)) (q (ReplayFast.packedGroup 6 0x102c00b828b1eb607942c0900700de024404f80a70576141407b82c1866e0b241a48ffa85773ffc00680091e06011407f80830fc601bc048900b05763fec16e834885774c9cace428b801a53948a0809f00123c0c05398cf1b6e3fec803891f1bde0b8cada41fb814e02320eac50d1ffe10a420191a082b7107c05381fb03aa056a0fdc41f014e401c145808d03f50a2e20f83c90a02029c14591010bae179415d95c920050aee0048f03001a029c28684e905763d6c440851904623aa40d8937c8577107c004858501da4f9c02b83fe8517107c28080a7096e130c8018ea901fe13a41188f5b011a03b2118c09100123c0c00680a7023e07648c882c91d0507ee6f881d5083e0024781803f001a3dfc0fd849d096e130c80180ed1d5203fc7ad81a309c602920fdd1012a960ff20eac41f014e15f48028443200643d425b85eb27764032024c0091e06068c09087e30fca20943f7818500123c0c0d180a703aa074c8038ffb0a063bb473d804881a7175c87a40a389f218a404f80091e06029c022864703ba3a0c16480d3018e076c0ec8ffb1eb60ba473d812d1fda3fbc14581fb014606840cb8c99243107ee7f6900500121fc43f691d5109a60847fe83c921ea12dca048a65265e3eba069d005012213e404f81fb01fa3fbc0088e7b01a508b61e490f5096e502458a41fb89e601bc8ec80d923aa175cc1090f51ff9072e0048f030c52068c0b28647200905960048f03024213cc00690c50bae43d47fe8153b0425b8497640efb0463d6a06bc5d92999021626a83fc80eb127425083ff00ba3aa2035d491014e1c9438c8fef0582402a01ec45d01150026004803d00ea15b40aa400980d6400c0048fff01ae401487b8df1086201ac80190f71be200f4b598ea900c20034b9187e30fd2204446a80850aa60564092812705963d6a042c0d7200a01d4314800d0b7101ae0048fff01ae401401e800d014e10a403588c10fce021480080ef1d525c8c1aa40ef8986399a035c0091ffe01ac07780d7200a10a4273806100ea18a40a98df10206146c24e840482a7029c92240ef807a29e2042c0d7200a10a4c80406b9ffe035c802842909ce00f403a8629014e01ac1e4830320024df475480ff06a501ae2b285531ffe035c802842909ce01d4314800d0b722344469889b1182606c80087df0c32140cc2294d1093a3aa407f851a8013018405384bf00ea0024801844d27f60fd2004c0091d5201ac0308085093a1284800809f0a023c44077900b0e32402422892ee81df029c13690090e4a3fbc172925901ed021600680d7200a110cb9187eb118603ec03a86290a3613ac272900b2002027cabd82f71fdd002606b9005007a00340538e672d66130c24e9003200213940778df10206110c04288c1117e1f9c44f808300121212077c061014e0fca035c03d00ea18a400680a7023a04940938f5b1efe01ac04981d101de3aa473396b32006054c0b0881b118602140adc08d1be1021601e96b32006029c73380d7200a01d43148103088602120a9c4c32002139420f845308a237c48048103010a22f445482c904625d62077c1251eb6049c7bf83c7001a054c20f845301de37c20a9c1251eb6049c7bf81d1025604a408e80d7200a003469e816122821fa48f68df12e46110c2239003201213ec4a240d780ea08b401ec03d03f5021624e84c30b26146a024cfed224e3fba01ed21d1be200f40248ffd00c2068403a800d035e3dfc0428f5b024a486c9dd80d72006100407681bf093a12845239001013e61cca2a815681db400c6f884432862468206bc0fb00d218a4006863f0c8e43d480390052002039406b85d91ffe0b244b184fb1c01021600681d1010a18fc80392c91026209cc3c85d70bb243d4800408582460744006926d200637c401e80fb001a1fb43f19381014a5c8c800849d08860f2452390048093012407d83348093068403a8629014e012480280852d7e0594bf690031ffe107c27385e6810b06840068084819313ec90740859be24cdc32390028093068405380c91eb606bc04285a3009201d4006843d037e4cdc86d849d2006400427c863f24361e047f193bb2202165a042c0851be1032603a80490342003407688a10fe603240528fff093a128c80091010bae06bc7bf81d10a5503b600682ba8193607cc1090030c7e401a03ac00d014e056c20f807503963ff407684d90342054c24e84bd1d5201240df8df108b202147ff8f5b019202943f887ed102a12ec9649573200d03260ad8075001a107c26c81a102a6127407684bd1d52072c7fe8049037e37c422c8fff2d7e401405380851eb60324a6f88a1057706bc8a082ca837f5c8c07d933282a701d418580ed80ea056c07680a705a6049404282bb200a11b40df854b02a506fe0e58ffd014e0b4c0428df1008640040ad841f001a06840df8ea92e4603ec251933285770aec75480ed05a60b9c15d81fa85cf0494c9742bb8576402405380ed05a602140e5815b1be23ff480083bf083e003486d80fb09460684a9886611f5e017c88a42bb814e0b4c0428df1200201d40ad841f001a115c7ff82bb037e0164076911505a7400403a815b083e00340538f5b05a611b422b8471200a3ffc6f884a70036606c75488a11cce450424e92c911563dfc2eb81dd05cd0b4e7ad90010912401416980530a97) (q (ReplayFast.packedGroup 6 0x13a40048f03001a06849b8849d09863ff40268557086a031428d88c1112a234c1f695a10b7d03160249003200a004c75481a10902021c9b884c31ffa10d40048f03009a12748ee862b09d205f400680c5018604147f79129054a47947ad8fed1f5e0814440853d11b1021e6f88103002d01260098ea90902029c69e84bd0092401c04381a126e255d46f8801702023fbc38082b521fe565a043c1dd010e179400494091a7a029c0098ea90092401c25e84f9200a120478180d326e202f4aba96b32c6a37c400b80211ffa060408081970aae2d447f7838b0e0257fca1d40d3802606c4754408780263aa40d89810809312f42f581e92aba604401b80250cb206ec86e80bf0e024eb487e91f88027401404f80091e0600340438df101f604dc7ff84312e46004c7bf81a31de2012400580d31ff9004e0438df1001a401409b8fff08625c8c3f488d50fca224c3f1889b0902072c80380091e0617ac00990f51ffa155c1de94df081e16ec62084f50d5a2852009c481010e072c80385eb1be2401409b8fff0862140c07d900300160684c0c913d00263d6a09bc481010e072c80381e3014e37c4802809f0012056c7bf85eb02be002c0d090d5033204cc09b415b879e03ec0048f0303463bc415d815b1ff9021e0fd80870517116408b408783f608b428080a100123c0c69e9003001606840d18f7f03ba44a47ad80870516401ca6185eb2226189a145c0ff09d208c2043c3cf0a02021c1458e0316260662145ca53013e00d401081330e4108b6053995083f73ffc0fd8089a00a0024781800d014e022402b8ffd27e2647a0fdcfff200a0024781800d083e07ec11684711ffa40242ab9121200e608445088d5046b1b242dd421bae22450cc1041fb9ffe40140048f03001a400c00580ff0342068c7bf91291eb6004ca7590070c5607ea009c4e700123c0c00680a71a7a18a40fd90070bd6247c3208e030c6e25cc1648037002661140eb92bf06ee3fea0fdc11f09ce076425d8c6f117a234428d85bd0d6236ba0e5cdf101f6005a076c4bd31c2115c22c90091be204047f783112f15005e802900100123c0c6f8803f001a005c80184430c56020c3f187e911aa072c07693b51ff9072e44d90010a0214147ff900b0e0e655a076d005002e400c3158df1088613a400680091e0600fc04187eb1186146c24e94cf0bae50241fe80a39be24014801844300123c0c006803f01061f8c40897111eb6077c472889b0c5613a40518fff08fa1aa44ec84110c2e0f140ed8904814701ac2b94017a00a37c405384f9002e14bc0048f03007e0034053849d097a12dc7548ffd087a06fc0d081a32b2e3dfa04dc7bb2015005e80280091e0637c400680170a4612dcc488ffd011b10f4022c557159d005e6f880a7002e085cae48ab3310611341888fff1d52028c0e58f7e802f18a480280091e0600fc0068ffd087a155c873400b80163fbc11a8df1002e086c03180091e06023408f8f5b001a03b4ac78938801708d40048f03011a047c7ad80ed046a07ec1438df1002e086c03180091e0602340908f7f0136047c7ad800b023a400c07f8045001a029c0df9723093a12843f3900107923c44aae820f200e3fb427484872682402c7fd81db264508d600b821b00c6446a10dc01732ba0b4c0fdcdf100123c0c046811f1eb600340768938811b00247818045001a400c00b821b200a023414581fb1be25c8c3f291b10292154c49c8287037e127411a82d3850e028405394ef284a46520fdc017014e65440fd42cb8792134c88041fba006005c10d9005011a0a2c0048f03008a00340fd849d05960524403880f104a235c16990070c5616e2169c3c900123c0caae98731efe175ca6681d316163fea165c08d002e0f240fd849d0aa62c520fdd0031ffe139c00b821b200a023414580ff00123c0c02280a7014a1fc43fb91d51186146c31590070822247c0fd846b20121c9433882e51fdd0a2e214815b1ffd023610d9005002e400c0048f03008a0034053900109420a2c6f882cb083e0232165c017001a002478180452006401480084a1051637c4053937b32a23ffa145c443037d086e80180ff00123c0c022800d043637c4145900109424e040df87f123422054160c57d01de401a145c1d5002d086e88b8017a00600347fe93371be2005c21084351ffe0a2c8024017a0063ff400693371be200247818017200a086c1458ffe843715fc9824017a60a1fc440580ff0aae4bb400b821a8577027c0048f03008a0034b9181bf093a4404aae85d700923dfa145c0ff00123c0c022800d08ba15f42c290071eb603bc08f88130fde46c498280a502923ff424e855300ae4bc20f2c7f1102a03be0048f03001a1614077416382c6130c053937d001238a426183c900ba10120b1c4c300ba0f240068a4703ca63840b141e580ba130c1e485c30809075604f800d014e02440ea841f089e11a423084671ffe37c4a7b90032012040cb9184e70fc6226c2058411002e19c414585051eb6160480382c1253107560048f03001a07540ad857d0b0a401c7ad81d91b9e45043f49723222e37c20eac1d5200613e425b8f5283ab07540fd8df083ab03fc0ea8fff00123c0c022800d29ca020c40687e50fde07947bf81a31e5602942a9849d07f907967ff81d501fe00340048f03008a020c27387e31136) (ReplayFast.packedGroup 6 0x4a5c7d7804b090a22b43e6820524023fb205dc01320020f04276992b113902967ad8fff002640040048f03001a37c401f80a50176606a052c0091e0600047ad811f002640047ff83c109da003420f91a1221a401c6db8087b256204a000c0091e063d6c00990011ffe13b4006849d0002400c0438ffd09463aa40528df12932013498680bb914222948a087eb1002373a052c0091e06047c009900109da003402893711fe644ac0d08f7f200a074421192ed06da201a043cf5b0002400c24e8fff014e021c75480a51be2445c2328f2d0b3d02960099001001a02ec0729004810f3d6c0009003093a004c8008fff09da0024781800d1a7a5acc0d88f7f03a2021c7f790f71be200fc08080a5200a02ee230934a814b10c4041836d0fc5021eb59805d259a4d22000c49d00123c0c08f801320023ffc1e0806f012e003405384a1093e3aa47fe805d2c9651047f981a11efe07440438103020a37c47f79117054a0ac48028fed1f5e000410292f8810f07440048f03023e3ffc0099001010e204c40a88272a3a061416485d9200e078c70b850b20160b4416b8fef054a3fb2043c1d100123c0c0068dce803304847bf4017a922029c39287191fde311c80540138026029c00c8ea9002e13e425e86470a5d005e00b9002809303c48018df1020601a405380491ff6075c04382f710fe65bc7f64087a01256c48014049a012400c17881c2802f005c7fe800d010e1f8cc6480491be1021e00b8ffd0026226c408976b05823ffa024c2130033005c7fe801300123c0c00c80491ffe4d4c801800b01fe12a4bb584e7084206840d191d51efe2304199883c80930064053803d002500660508091002e3ff400980091e0600340538df101f600640d18f7f009214041e7857d0b0a3a0c8038f5b059203bc08f81d9228246443f484f724b6402ca8d9008809337c400b8ffd00260024781800d1ffe526465387e31136204498680d529d2373c97d40199be203ec0048f03002e3ff40268013001a029c00584f90c8e0064a4c81bf093a14ba00cc00b00123c0c00b8ffd009a004cb37857d093a401c0f280a4802f004c0b181d51d51004e00480131d52005c028808700323ff426184530595006605e81a1002e00647bf8049200e0024781812100263aa4802800d25da02ec40340bd80263aa400b80510092401c80280091e06003405380bd097a130c8018ffd086a18ac2ab85b900123c0c46880bb90225c4405f408780263aa400b8051200a002478180a71ffe021c05e849d097a130c80180c51ff9021e0249007200a3ffc0048f0300323dfc09080131d5200340d0815302c63ff200bc049200e00647bf80131d52401424080a71be2005c043810120063fbc27c84bd01da0c447ff843101760684c6d816481770024781800d2d6606047fe855705b26082024c0131d52029c02480bb0172078c0fa40bfa36e3d6a05dc22f0012004c754804909863ff40538f0300323dfc090849d097a400c05f80bb0342003480292ed101a1fa4c648df1009a10d42ab880f1132604c7ff83ed1f5e1984804845f022d02fe0048f03200a155c0268435001a014402d8df11f5e63243f2889323620fb4114814a8093140c0048f0300323dfc09080131d52401400680a701a63ff402480c1017e2ddc0d080251be24bb4778849b100e031c2eb93088093002478180d31ffa013400c8f7f0242024c0098ea9200a003405382870092014402d8df11f5e01a421e891f059209dc7f6820504de21443f387cd3192020c1de900301da3ffa024c0d31ffa01240048f0300323dfc09080131d52401400680a7017a068497688070e0206847bf809f0012029c48f82771fda4c6c7fd8def0dd23ed44f583a881a7004c0b18ea8809300640098ea9200a002478180a7026e01242ab80d2826f00640098ea900123c0c053804d01a73ff42618a1f288101260048f0300323dfc09080131d52003405380d310521f9c405804902923ff40d098d28093029c48f80490a06002478180191efe04840098ea9200a003497681a1026e37c4c649003097a18fc2974137813e01448ee937104ea123c783914a81a7029c48f80490bae0dac0048f0300323dfc09080131d52027c0c4818703a606847fd8def05c6402c7f797912b4501260538049123d03161bd981280930024781900500263aa428194d11ffa155c026836b00323dfc090800d05920a047f680490292201c426813704e20804102828722fe3eba024c0131d52029c0d08049017a0094c2240498032004c75481a1013e124402487551e0e398c028805b29dd0126140838927be0e1c17194af0f523fbc7d7952d2896553200cc0131d52027c05380c5200e140c2f581e901ee00640d08e03033600d40108133017a02ec9cc84c704ea0e2c1718b9680330124801900500263aa406290070a0617aca688ffd086a00247818557009a07a4053809f01ee00340698f5b023e4bb4403880f109a226c44c981f1ffe440424e83e7003204dc0d88972826f0b241b5828104e63fb2069c0c5200e17ac281809f014e04b40cf9331063a32648a240c580263aa40d880c500263aa424080492006021c02890050c56182c0048f0326e2130c2628ffd3122155c5a5864d0f8a44a45988b511eb60c14364821b1fde40244908ffe818b004c75484810092400c04390050c56)))) (q (q (ReplayFast.packedGroup 6 0x2aac5f785a9322502262e594a30dea01d424e91fb17962a8c1f285a90a261afc99f8bd30d9e5bac861407586d62f3c3d0888d20b245ea00dc6f30dee006c5b4801b0eea006c3798aab17de16bc3b593d1124a24b446388f500ea52e43c4855b0abe2fdc29a83db27ca2c7c5fe40758b5e4f4449288db118e1dac4e4838f017201d45fb8dcb29521c141ed85632912156203ac5af0f1214dc6ff401b8de601d4379808d01120e5c00d408d81461bcc04680a5211a169c03a80a707ee325cb628ad2814f09f42a2838b1e520e4c00d40a581461bcc04680a50ed64f44497888d014e2b84a5c85872c2a0c7410f938b00e9029e379808d014609f4a4f82f5077601d2052d6c52bd204e4a5c83af27a22ba44928537118e236c2e3855881471bcc37b92672d8a2e6204dc609071e02e49c88a34811b1bd4379937f2455022655e96c518ad021e3b688ed0cf5006e364801a80eb2f4463d96c5159101aec758560809b02cc16140498c0257fa022ce2704b240da01fcbed14aa331201ec6f3087a110c7fc401ba9ce4854497888d290d005611483050de65fc48c340138036004c00a8a768037004c00a83092a5a08bc1b48fc1161209441dd40199536088c55540178c02180c0c040158d92004e184822f170655241b48fc0801b00bc01a8c24801737eca838e5680130d7c499400180020034803400180323ff4000800b089a400c009900100121284754805d093a3fcc7bf801b1be2040c00a85d901450036004849d00323ff4000800b089a400c009900109423aa402e800d003637c40818ff31efe1144804949109ca029c0f1850701ee164416481c08013003400d8df10016107c0048f03007e000400c8ffd089a400c08180830fd6230c009900109ca11448048015200a146c315900703c6005a00cc015200a002c20f80091e06006c6f8803f0002004c800800d1a7a155c0e7900309f6115c80482631f5e00643f2972309723aa455981c526920c4495a93a0803300247818015200a155c006801b1be2004c80083bf0002002c01f841f039e400c22b900904c63ebc053889323620f9c24e84a31d5258d40d081b100324bb200ac00b083e006c6f8800100264004006845508b6113c80190091ffa040c24f83bf0d7e54c2005c01b1be20004053800b1ffa005421e8439008a401200ac015200e002c7fe801b1be2000400680a7007a03bc8a087e93192011680184fb24c900f60058ffd00123c0c006900527e2011200ac00b1ffa006c6f8800100123c0c006857d0b1240142b8808c80170024781801b1be201a4000801320020034053803d04da402c27880492006040c005857d0b0a401c7ad80ef023e0764409881527864c8c3f782c905a23fb47f78307050e0a947508ea88017002c0249003003637c4006900508860054803862b15a100560249003003637c48028443002a002c00083c700264004004800d014e078c2c48acd03ee5cec03a40158016006c6f880492006040c0099001000200f4136900b09e20f1c0048f03007e003424e804d200a110c04187eb1186146c3159007002a5ea2026c01b1be2400c0818013200213c40048f0300d2000404b800d014e15f42c290071eb603bc08f81d9102a4f0ccd1932305920b447fd8fed1fde3bb4183834f228d002e024801300123c0c9b29401009a3aa400581a1034647ac7358f7e809b0024a00800100ba4aea024c001014e13ec2968d3d014e00040268ea909f6004c800803d04da402c27880091e06127426484cb00923d6c2c8858d200e17bc298862921fe01ac7bf81b32bd501ae09081a32aa901260538001009a3aa427d8013200200f4136900b09e2012488690068093006c6f880fb00123c0c01f800d03b208c46e78f7f1026068cc68403d803637c400080132002002478180a7201200f480184fb00923d6c0268ea901f601ac22390050afa401c27781d901de08c44098f7f104e035a035c0091e06047c8049491003637c400697230fc620440b098cf03b23fec8038ddb1565013626694228093000480494910036077c2c88049009a0044559404d9ff6026c8034049800213ec8049491003639ec559403da012000401e8f5b03be01aa01ec00d003637c4804844500123c0c01f810301061f8c40887e70a1a524400080a71b9e4b240ec8f7f200e141c0248e8280370004116803d200a006c8018001002640040048f03001a3ff402683bf086a127c2ab83e7112e2354043845f046a4022043c0091e063ff400990010036400c24f803d200a155c21a8087298e323a043c03d00124fc201ec001014e00f200dc28b00030024781800d1ffe021c052800121ee3ff49a99005011215d42ab8471201224cc3648ae48003029400081df1ffe37c400d843123de401200dc0091e0600fc05280870342004c8008fff078201bc04b800d1a7a006cc0d90c11d5222948d881b10fd63dfcb77812102021f2c0a38fef04424d247d7805b2599029605280870342002c75481c5038e06c420f91a123b60012052c0870342002c7549003000202ec08180a48177004c8008fff303622943f580870342002c754800100123c0c00696ef014b46dc6f8408786fe00067ff801320020f042768001010e004c8008fff1eb6000405d981b083e0f0427680a500123c0c08f806f012e003405398e32592633c1988f7f1ff6) (q (ReplayFast.packedGroup 6 0x2a2c35e926715260f842888a8f1ff10aee2b68a94856b08a408f42b18dee5c82151c0ab0517295408f42738c1a5b3a138c8fd045254f2137d7190f4e467a134c7a529a9051e0ee8146801b0084006404d871e0132128c7011b8108d63298ab884630e344ff41ff8e9a07fa116c657171508860e8987883cf079c73c406d8e1a01b210dc7012639084e329913a84171c0449842058ada27720ffc74720c507ee3b3932a83ef0cfc98b41e98dee4eda0eac6530db1072e20f8a90838f018cc2341c58a921d943e285c90bee3024a9b861a8383172430f8e7517a906fe37a875d2a8106ee3b1948104465752055cc6b037e327c0dd8339194a308c05581c12ed22cf430593c7295907065ee81a12ed2578ca5681391a4e299a0dfc1bb067232946118399015606fc9e9941917120e2c94786f100923e720dfcbdd0bfe06ec19c8ca50f8a1d94611839901560c5464a8e87171106ee0df81c0815702ac62781bb038a2cf20ddcad3189e0e5c5788bdc8157313c0558c23038e072c0dd8c9e83970e5cbb4928f295a1da49e941c78de261947ce81c7167a62ac65186532756326c51e8c9f00fa01220e3cf9d30ca615c64f83052ed23044a5641c5872e0714652876b0d924f020e2c1c130ae2e247cd98d517b906ee0dd975083832f740e286f130ca3e740e081c7189d0706519831d07160ebca1c827d27be4a2498383a30382151465287650ef6072caf58ff121aa168401a80210e424b9a0e5c27d28720e8c0e1d107293d06fe5ee9351038623dc0df88852f4e313a0e1c6f130ca3e740e58c4f03860e2c0248ca483973e74c3281c7872e218459e8af115a506fe0df8393155a2f720dfc31d037e31ac0e2d3512aa5070e18e876b0d9207040df922283831b243b587871246435c3ae8393075656a4635870519465064c068b88837f4e64c3241bb872e06ec5c497a517b906ee36b81bb0bfe4f4c8fd41bb8e0201f4aff419ba70a00fa03ac6f50fba22dc480988f07c2193c256403d80ea2ecc3b981bf02b641645e781c317fe00f40e390cf04d65e74382974480eb07045f286f5037606fc82c81c702b607045e7803d0e022f9437a81c317fe066cbc0873506261cec03a942d1285066e0df905902b607045e78be50dea070c5ff803d04d65e7418291fb0e0a1cc4a7e407589021d940e18bff0efe06fc82c815b038201d4588865317ca1bd45e7803d0eb214d40cd870500e209ac0e28bf50a8600fc3b0928e838b05fcc8393fc833706fc82c815b00ea2c440e18bff038a03d407984970e1a0eb40cd8bf502fe3e5a0e2c1c103862ffc32993b8837f07040e18bff0ca62f9437a803d07164eb41d8827d175a1c140df934718021d943bb81c5063a599c2f697b0838b070c5ff803d179e2ecc0e290d711762ff20dfcbcf073206fa03ac1c317fe194c5e7803d00ea30040e593ad0e0a2ff47219757037f06fc5d941cb80ea30040e5803f03822f9437a81d50d521cdc5fe41d583aa070c5ff80751802072c01f81c117ca1d8454f90d70ca65b0c3829059212501d60ea81cb03822f940f4807502b507a60e08be5039600fc5fe83e503862ffc329803d179e4eb41d8870509021bd435f83050e525564488821f11665cbc6df41d5839600fc3b081c117ca2f3c5ed8bfd0d7a5d8a0e5cbfd007a1c040e08be50dea2f3c0ea8bdb266a1af41f081e903961cbc7fc8911121e087c47e887521ae36fc0ff815b20b23d220f4c0a103822f940ea8bdb07c24cd43af86f5294d079664c943883ab075401e8701267107564e281c317fe1ddc36785d10f3a09141af41c5939a57da0e0c1c117fa1bcc3af8bcf038a2ecc1cc877303862ffc01e81d5162207940ad92c3301907960e18bff0ca61bcc3af8bcf14724eac5fa41d583862ffc379875f038a2ecc5e7803d03aa09ac13e815b25e60c6a0ead79d293e1c1417a81cfa34a57da0e5c305179d07160df81c50e0a2f3c182917b11121f7439486f317f9071e4398bce838b070c5ff8653179e00f4c06807102b609ac4398bcf2f021cd49578bfc83872f3c0e18bb32ade252448490fb17f9070e5e79627037f00f41c9943920b100f601e8bff16ce370c5fe403d837e300401e81c717b500f60e5865317fa1af4a1f8bcf037e30045b383091d2e08bc0e28ed31f8200f43c882690386211c3d982a283972ff43af8bcf16ce1c140e58bdb0d7a4b1a0e5c1bf1802071e36781c5a87e2ff41848e97045e15ba0e1cb6717fa3a5c134884711fa5cf4a478be51f5200fa0e0c6bf17f906fead08bfc837751cc60041a38a82516a0ccc6f325c9065e3d0887d327a42b49fe86130416213a0c3c7630dee24da0c2c64729f50596cb4932082c73c7c3ca8f4082c3381c3ca8e1482bf1b14040801482b7317c52a8bbe82a71c1c358941682970da41ac4149ab4252e20a3c1b1225d04de1e68b0682435decb39411f95561ee455141178c02520a082d7b9254103fe35789892aad03be0a28ec281db2bac66185ad1939039612b8d8e81af3a9475682551b3d035618e8fc281a7417c82d84311c31031e3b894fc818b40ac70c401995160062060d5491fb102fe1818f76817b105c3be8e930b8660e205dcc3f3019029ec028632814b14dc55f40a3a39e4664597408d82fa0e4ca71408980b2049c0db815080eb1bd4a5180750dea528c49b88f50112) (ReplayFast.packedGroup 6 0x81418180d30b325adca00856d002201f42a0876704261df4329837503da0efa109c205041600c404f85c10606034c2cc96b72802004403e854114a61b4435987df0c4239bc5778a1f06ce558c830420b840a1c0ca0085c101a600c4008820b013202c4109861f0c4203dc5d78a810e9a0e22109c56d0b82034ca0080310a8245247d0821284170814381807d0bfe1d9c26e90fd0bfe081438184dd2d6e15b42e08031002215041ce95510e060754a2686ed04f602fa102c20b01a600c4008807d0a8247b490d82350ad20874b3a859f284e16740f1931f0ea208149b28e6d0da24e5c31e423581a6104210ec3c72ce5084e2cf8de90b35082ea00820583f2034e303807d01a6500410540d38022084c10e876700620814090807d0c0e1504a3191ed29b64e8c380814d03aa0d9c3e393bb01a608d460c82cd0b6e0204710423587520d9c09c8e1920be08d4151811f0592111c8c740d387520d9c3808c210542386482f82a3023e2b2c16480d3088e218493c837b20c10a861d48c21046b486c7b0421d8a82084ca6d814d00fa0814a31801100fa009c0a583c72ea61d44c00979b272d084e2e0807d0c0e082e2248121ad42181cb8c80110a821de42e292d5078e053403e820528c600c43b381690f8a5aac11a814b1ed6087451a8120840b06bc102411b823614a43819260840b181cb8c845283db44c432d820a83473f5c15f416980fa2c6401881ec824f0d9483d4031802200c405ed0b91fba42bc2e185412a22502474980bd02d2100a035d253058d00c603581a30062049a0d1c33d2b420a82018c07d0e02500410983f907e24c3c0a681d50062068c13d8b4f040a1bb428291032776022495c412780d6500410983f902a2049c0948011067a4c3c9ef9941069a24a40c0434d980a323457a8b5d15e2318a035c06b2b4201ac19e82a184260f6c1a9406b867a170c98780110a8201ac602923315ea30f418a9159027204fcb9d8b5c80d701ac1a682a11d6e2bb461b8cd5062a1ac484c8139027e5cec5ac42a19d6e0a821a6ccbd184e2b6c3618139027e5cec5a242a18dea4e342da82a1244501ae08f803d00d61e2c5f3433d8426170c00885410ef25bdc3d3973125aa11441af879c842753c4208403980720816380865b040900c63808031013a039ca3482130735081613d839a829700ec78398a8805f00bc0a84053863e0c8401d841b0caa0d3479e40118022052c19083e9063e014c78881512d421c049a7856d0f8d014e0a58755063e0c841f480110e021e042a086e70dda027413b803b00a615a42b583c7294a16740a8850b02da380438087550dce142c18e93632551014e008814b063e0c8438087550dda027401d83d90832106c9bc401f813e504a008c3e90e02018402f80592d6e004498786050cea13842468aba80230fa40a5806100be1c043aa805908fa01f4163878100225a0c2e287a7233e1e5c1a0833f067a4ffcc20910106f6141c88186e680230fa40a5806100be1c043aa805908fa01f416396b700a6009400f8541040a170c79986e70022105c20a943b0da63d42008c7810b3a11dc0b68010840b052c18e83e900c2017c3aa814f08fa0604b5b8053004a01f4102843b2202119221dc5290e021d9c37387c70f6e159c3eb9505087511f6380807d2d6e17e4c5196830f8d1196c228f212a3d0e6e374839b0dd90fa61f4814b063a1194c0a446b8f8e628a232c01f0e0201f49a780b3269a59b453d82511ec90fa6a00814b06420c7c3aa870100fa15041f4917d0076119478883c70dda09dcc0a8607269e29ec78b846b18965dd4b53446b86420c74417977521b91196a008541312e07e21f4c14b063e08ca0a5c14b28020fa4230c60703f10fa61f485c50296114ea00807d08931d9c3e393a287d3052ca0085412e7607e211ad6ab0075052e3c0814b0e0201f42a0876707d245f44b596b7029e07e2102cc9d05462f846288449167d052ea5a865b06ea1c043c0807d02d60534017814b046a114c3c0820482970dd42e2814a88a70d748e29074882315b40fc4403a28e189a017c02f02d61e04201983908a207e4ba8854d0ffe052e0b58321006a1e040a599248807149c017c54d006e0084017919730ba39f43b3860522224112200c2551fbd0ffebc793f287eb52e41128af887e7345c3db43ed8efa2c0a1f3d2c526c1039635a86bf15e5035e06b80e51b1a097474e40e584c603921e7d8510ff20afa1e2c0e124a90eae9b5963c87130eac1c443bfaede3c1c19343ad8452088c5c843ab94be055420e97a90a823d521c4c33302a90dfe6f68de70e3a377203bc07714350dee329868522021b9a1bbd29325ae0b1a1b6d2130fe90d66352954686ab3c3cc4443539dd6301a150c2a115e60d3e35d8c0686930c1456440778056136c1a4817300ed00ae0158da304be096477d434989b6545219ccfcb1fea095c8fe43359e72387a199c54125a90c6e1f194648617050c7614307a406056a17bd30300790bc6346957e828f051c0d88fa085cf1ddcb9f42d9823e295455e42d78a2e1bcca0194aa85a704e480b42cb871e4e8a164cabd0de62b04bef811e85831aec3ad42bb85761d9430087c500fa4e8a15dc7c50546499c35e8a8b0582180416483db07c60aea164c7650cda35c44818a8d10d660c453a8b37065e5c7c54a42c18546))) (q (ReplayFast.packedGroup 6 0x70e3b283d722023c84c22859f0f2a172c4f98b850389067e007822f01ea0e3418e9623070e024404a81b11d3e4ca4c248eaf04be36420cbc143007d04d607a8193001e0e340cb831d13b6067c1c383a506860a0cb7c916f30921d9404980970122035c3c894f506121b7451840d79bb204d406b419781ea003c0578191011e079c0cb803f134627843b08b8f060259a20cbc1c3131a266c3b1819683cf064c92b838d0a8608c4a31862515dd070e04b8091012a070c37b81e910ba22e49e684071375070e048809506f5064600780f5132a284c0c88a0f015e282437e88b513650646509800f032226520cfc31d0126025c048980303260e941d18f8d1d1a125c70b41919366024c04b818d830e23849ec413585be492207ac00f012603d408d899131ea263207ac00f132a27a4049809501e9046eb848091012a215c0f440f59366088c8ba40cb92aa0c044ad400f81ea032c0e18ab10122025c04a8eb50236003c76897991eb1003e04b81c30122032c00781351dc5003e07a800f0236032c0e18ab1033e063404b8091207a3b443bc81910b421534be14191812e0244558819f1d0a025475a93570186034404b80910cde1a64cc78eaa826b06340c840f5801e046c06581c3031a024404b80951d6a03d455880f321ba04d48dc87652c163b440f386e12b3d079e04b80910549070e0c6811b001e032c0f38279071e0aa40e182992d710aa617292b884f3032cb5c811b071e09e492092b884f3032c0c682e883cf1de408d800f0dc61d9413c93cf03ce46e47d897c083cf063406580930122079a13cc18d02361b8c065809301225f1c0ee81e786ea3a620c6c1e3001e046c06594d90ef21d9455890dd237217a401a87590c4e024404b80f50a16141c329818d06e5046e065811b0126024404a818b2739046e0658093012202549ce81e702360df4994949e823709e40f3811b0502527c1728b2e8237063c06581e7071e1d94c1886ff023636f4a1482688237023c0c791230552182425b811b16710aa637f808f056652120f3c2a9001e032c3b282ad03c209f4b5c81e729a6540c59c877b27510ab6065800f055a0aa2174c091012a3aec75c87bb1d650ab66df8b2f0dbe2162154c0cb0122025c04a827d1d690a9677181918f763b7a0c6ced904963aaa007d343001e032c0c8818d0e060e3c0478097012202542498dcb290a3cdc75a419189262ac2007c1210196024c048809507d206440078e8b2f8e3a3c2018ab101260244289849720ce3a52007d363001e0a920c8c093012a290c0ad803f0dea4ff43b092f2801f17ac0478091012e02540658eb504ee3c5c13d85fd0eca0b2c3808191031a06840038a7b2652612475f8d9b001e3b5403181d506764adc12c82651d561a1c770400f8186003c04b809110123b743c98ec8854b1c040c881210bfa032c04782a91eca09dc15242a9aefa17f43118549071e032c0c6870129c21d9416581910242024407082a504f61b8c37293b926c6001ca5d94f32dd60c9c15682e905510ab615682e986823af4765871d1d9d0ab690599370f2636547658e8102e24122154d9370f264052152c38f058a0b0c3fa94ba832f0c0c9fb40cb81720a1c06180cb019a033c0498097012a0a9415482ad1426290c52c815b0dea4ff40cb887b0e664e9a156c093012e024404a839b11624f341df8a08855306c405680b3071e023c9ef870104fa1d54192902907090a960d885fd07b20fe405680b9012602549a183e9055a10547c28f9305520a9417497cb132d10560478093012a145c2898a2513e24ff443e894f2b520dcc31286cf28290ab605c82ad0a26100e1cb89f0855b0e3c3b28093012e02547cf8f85055a0a9437194f51f123e9c38d8f8f0f223e921fcc50f254d0fa60498095141227a437a939f13650f660d880b301721d9452186f5268617f41ec8a13011e024c04a815b27fa21f44a7976506e6126432983e9198e30ac3058f3f2f4627821f4c093012a09ec69187a087b3284c0478093012e34942fa85f30aa2153c305814b327a056a1dfc9f114821f649fe439b812602548f8839b141e4ff44fb439ba2d20e26049809727b10a6e0ea83b08533067c88087650ef242dc2d0950301e63ec205dc0ad016602e49a1818b031e09f482a80bb00720754855401db0ae00720e2c091012a281c4cc8a2b05fa0a6c9c3401d89620a640e297410ba60074290808f2ee21f143b280930122025431f897f0366380474c8e8b15620ba437183759d1e1eec74d401daee20e341b986030f8a1d940498091012a19345ef81f312fe06cc7458ab1003a43a474d8e890cee3a44bc69100853312c43e281c50ba607cc301852317be56e4ba083730eca024c04880952ee225fc0d98e8b003a1c1c74d41c5838a26cc14c898d2ee20efc1ec89bc838b07141ba433d812202540f441c5871a0e6c1c48143067a27bc2d693d7038a27da1c4c38d012202541ec8a0b133a0e244fa43d9871a180ca909718877f1d841cec091012a07a437b90e08737024404a895b12aa25641c4cde510f20dee42d81e886eb12c4bb843538282047a1a6cde5139d0cf69f18de4860722e4a2942cd875e292437c8a6c85931a1cb5d42a38f060812150c6bb26bd007e30486ff2836138405a801e846b1e0c00942138dee2da2105d38912e907b6105809f0b82) (q (ReplayFast.packedGroup 6 0x4d0c03340cb938e000c36481be81474fbc0014067938e37944fc405182aa1d9cc36401f942e003ead080038006007c4ad800f027e26ca007c003012602440d5801f136620e4007801f030e265200fc00f0236263408d8003001e024c0488955027e069441c888b2a4500768c0923a8007000c4ba800312f61d8c007839d12e1003e028801d001e024c04b801f00ce284c52c80a3007e032c41a883110e245a42ef85e12b16182c39c87410ef21714008859b13c205749f440cba712007a051ca590126025c048938311c620ec9d9803c80cf0074049809500ce283c52d80a3071626fc4fb93fd10ee458ca9d40a3803a1c0400787c50eca4e8c02485ff148203345264067801e1f1400f87650126025c03380a300fa4e8c2ff90eb14a1028e049809112d2032a033c0a311c620ec03e8701001e024c048804900ce4ecc4dd40a38126025c9c1807d00cf1c0400787c50eca4e8c02485ff147d007e0018051130a028c4708067003d028e00787c5003a000c4c18093012e4e0c4c085ff02d1007e00189770e0201444c2897b003a003c43d894d003e57dc1c5827d0e0a01240514067803a000c4c180cf11c2019a067c093012e4e0c008898080cf000c4bd887b1116033a028c01d0006024c04b806712f6260c9ec805111c625dc446887d019f007c18e80b5a30a4e62033c093012e4e24418916927b220ec00e80c314b5007600787650006023c05a801d0bf60ebc24985491ce64a9c9ed819d1a4e04cc30580350042282c390876106e6285c38387710de6497a00ec0b500ce28249fb86f5116e0072066c09701221be41f2940d270d032e3af928a816b024c04a8067016a4e2441891f127fa20dc45b883b012e02449e680c3148a0ebc4fc40c38ebe257a05ac0670006025c04880b5075e25f44c3875f0df2453c9e640b5800625e405a801e80cf1c0400787650006024c048806712f6284c3e285f7278a27a44d98de510f620e49d98a0b2cee3e0a033c701001e000c061838b075e032c5218a630df226143af8093012e024440287a1116e20ec25981ab07b60f9409c8067007d032e2fb95fe8187003c00180c31812056a061c093012a4e3a00fc003012602544bc93fd12f5007620389b2801f2884001898b0126024404a800f135607a442e88390351003e0078a21003a007c1668a01069a02d643a91f6803f4e940019389131500763b189ce801f000c4c58a612712288404980970122025441b883110b645a40f493831356295c1c481ed14d1000e001801f14c2288400789ab003a21548b48093012e0e7439985e0803b000c00789ab067a2882007c0b52686000c0618a49016a003c04780970122298400e88df116e09f401c8a6d01961be405984b307c20f9451d8a570b9a3cea065c01d22d2000c0618a49012202546838a9e818702d4001800f144202e453680c314c2007446e88df11fe1f746df821f0de6507cb8789cd06e5030e05c808f032607cc55896b903e2122c65a40b5800601f4510808f012e0244500834d10f6238400e8a61072e02d452480b90926372c768903d156102d6001800f069a47c40f68a570ec22a7a00ec00f0006024c04b938303da295a007c00314d2273c00f8a610712238c43e800f1bca2802007c003139e29a400f8a610ec600744d5838911c224dc258807d001e279c0488095063a183413e943914da4c1c37c8eb90172292200fc003003a26ac00f93431401007e0018a21139e1d8c00e89ab012602546f2917510ea47c410f88851ee22a7c524401d8006273c0018a210ec60e72007c003139e000c534800f1356000c00e8a0114424d0c0288a60803b000c51087630126522c1ca986314522922007c0031442024404a969706f6219a001c01d00060644007801f1346278401e8059873202d200fc00f032204d40018059133e277c4df801f016b0c5464a405980a2024c04b898f031a26c2028c3990126025c9ec92112fb9007e1cc89de800f050caf140038eca03d418e877b0196067c372966700a20df40c5801f0502030c06880cd019e024402c835707fe16340d898491e4a001c6ca8ecd1d8e53e40bb800280b30144065819f01ea003c371876503160164258801f05020e3404881b5036261249948f250f6e001c3c98791294602d44378177170e3682065c0f500a2062c258801f001e0e343b280970122035c0038ec9036a612499487b71b363afc3c993590195035e0d88050816b02544aa80190196499c8714051833e03d418e8093012e60040288ab11f1a0d0c92792931f023df412a8dd080a3007c07a831d0ef604d41c6876500a2073430494d32a05014606b876501ea0c743bd83d700b204d4007819f0506023c01d9801003e014405a805d00b6440479096b10f4e06e41a281c28373024c7bd90c91ede3e6c4cc40d7803e03d40c794b280b3181cb8c801f801e03d40cf8283026a007c8b7828100b239b455840598126025c0db924925263e1c6e8825f1ef9007e07a819f05060c743bd81350eca023c049809107ae1b94bb7803b00b2007c7368e8c803f003c07a819f0506023c3b2831d0ef60f5c372976f0076018402f80592cce151c58b86dd071a024400f8237068e0e0c06b81b921b1007e3b280f5063a1dec007819f026a0a0c1c68091038660c4246801f0f261e447df83090b3e364ca2184172bc9) (ReplayFast.packedGroup 6 0xb32096c6ab069d03ee07d82df00820a8c132810984c634aa07dc2df008203dc22681d302121eb43d780fb19e6635c25b82e5051e3c9477a41098d521d1c3a282ef059d03ee096804101ee011c22680fb29221aa415b810f0212380429742b7825a03dc2268cf105be338c1518ce9083e01043b28cdb051e068495287f123aa0cecc34428f99c60a8c6748cdb051e1eac3d782c70ece4a7c3b2992903022c0466e412d81ee113467883c109da0b7c67182a319d212742668cdb056e4bd207bc3070081011e02087651c620104a4882df05461ebc3d5845503a6011c17484ff05de04b416382bf021e03dc3a4977530a10ba622a80410d520b763a38745059f1d94167404788aa010435487470e8a1d9402382cf8d3a6212023c45503a60bbc02342cdb16e01020e9c0410d521d1c3a2833c808f0104a488dfc80830b7c1518047008211b41aa40418e8a1d2478e80408397096469440fd84aa34ea020c2df008203f415187af0f560afc096c765002503f608c8eec81f71d143a484fd0b2d011e16f8765009e1b5c67d8d371b0a0b340e540418082011c67d846d1a3d011e02082a3008e03ec23680fc81f70104027c7650ece191c2ea404780820b7c3b2914d1a6d0106027866f05be0c0c023841f01f6338c69b8d311a6a118c0208d2f05d20a8c69581010eca09640418d2902ea34b41b283471a3503ee023841f0606013c33782a30e8a1d2407d8ce919f633b4678846300de33bc1de825319ca1a1c67e84f5081a47542cb82a319d21d2427e812d2996336c0f18e17324e091ca88412d89fa1eb43b387ab03ae074c66f8ce1023243e431f812d0bd614bcc9396f309bd03ee18182a301f6097c6a840fb808e0a8c07d846301fb097c6ad40fb809e0c0c02380fd054611ec07d825f1a9d03ee20f866f0546097c6a682551a9634ec3438d5d059e03ec17c8356859f0b7427a82a303524dcc0eb81771a3a3454092929a81fb0a8c67b825f1ab1011e18182df0eca02ac1ba80470dae3612023c0ab05be0a8c3b381cb19d233b467882cf00de108c67783fd096e133424e8cf319b613b402380fd051e14fc0ed910d19f1072e05582a30f5e1d943b387ab087a10c46b68d5107fa13341638d0d051e072a1bacce31a6210c469a4303809e0c0c3b29138860733ec6c28417059b1eb43d787a30f5602ac166830300c20dce2aa8d1886af155468a40fb8546040407d8d08809f0b7c15193dd06a901060208cef009e338a1aaccfb1ab60d3612f8d36868b0a8c12e825b19d10b7e16f876506d10cf635198b6867719bcc424327972e08ba18dcd5b04b23512183c7651c610b963b383c9096e101216fc2df05ca357a181c767089a4aea172c06305461ebc3b387ab045e4f841198405099a01aa16fc2a30eca352c67582df1ace1b5c369845708da19bc6b08d6505ca096400042e98fc6226c20742e58546352c08087ad0f5e1e8c3d59561238a35a41f984f502ee4dca16fc2a304ca352a166c447087a35ca020c043008234ba159c9650155015e05587ad0ece1eac6c08cfb084235cc1fe91eb322a015ca5042ad8eca3162154c765054b11cc36b42a38f561d1cbdc910685431d9c2d382a115310a7e3b2954e853b5524688429981e63802146c2772f724ae20a9c60302a502ae0558a550f722f1a145c3550b9d02b605680b328720c7464c93df175a063c4ae428997ae00f2140c7632c65003e306800e833700f40cd8b58813f1f248748e22813b027404f932c84f30c8c77b423793a61bdc5cc42318dea1bcc655421380364882105c6030595081e17a821f132d025e758809705123af2060c22f018107a60c0821f10c61d7447b87752406208a0f3ce97060e00f20ecc4ff11d50716a699298833f07640cf41c3840e53020dfc94b0fba5c3a0a9c38d2bfd021e38386ab0ca21bcc043815304a647fa0dccc7b14aa2f2a049d1590e822e6a005c093001506ae37982128007000c97c41a98006310a06cc00301b1069600191cc833f000c8c8419180061f2a0c6c00323b1061e00187ce82d331340ad4161ad6e00ba09ad5bb049504ceabf83ce82375bf460340ffa08e412a07ad47f0635035e1af919e81a303840718e00819f51fc59d40cd99a25d0466740cb85fe0c145bd40b582c2384a051c1432a65026e37b970a812f3ac485f828d1f81025622684b70439024e049825904ca4072049cff720ad024652a8cbe811f1bcc07f406785162bd200fc1390135003e9cc827d07260edc8e140038006501c051801f00ce003c41980d30415007e0338857003e024404a81e91319019e04788751bca003c43180931322019cb1d801113ad019e43a808f0452019a049c87510ae024404a829d00cd023e04782350005023e00f892f111a218c047827d012615149cd801f043e0ca418980b48127003c1518002801f024c0078a508127032c06688db0006024c04b9383019e0344ad08a5a81a30ebc43a80032b42019a067c0970126236c9c188751066024452089bb1bca4ecc4f8934312f9033642b801f01220334067829f1339033e0668857003e024414f899b131a025c04988db2706267c43a8833012237949d98991015e25c2066c857003e024404a80cc8197215c00f8091012a003c06580cd83d22692065c0970126236c5289383093a21d4066821f01950336001818114b6))))) (q (q (q (ReplayFast.packedGroup 6 0x398440f8be30c020454a00813b82c25a0a08acbeb057216b40bd4107ac4e2fe207cc0f9020e2f3207cc13b01f22ef4bd38115110904ee07c813b164a637c5a9413b94aa316c1cb8af115d103e60d481d301f200f463f8ccf1b4a1c8a07cc1cb03a6089407c810794aa320207cc3150ec61dcc1cc96852bc6026ca4e82812ed221b4bd7813b110e222444186f10de6183c10f887121ae4facafb870b0e2e1c540cf80f904aa041c0508ba107160b141638275061d08965e687b917ed074e0d48bb11836548c44281591865072e59981a916362c3c1cc872316a506a60d48b0f14aa2d4a0d4c041063a06a40e58a1116f650e41c983a3074a4f7c7f890d51902008401b89d32222251cad48c828397072c0d481d314aa2e820e9c04131fe0e2c18e943927be09f4380839307460e941db93192c4e43540618021006e444466841cb83520c745b28bcd04fa1c045fb83b7018506a60d48bcd01361d7c5fb41a994aa1bdc3b188f7110a48f464041178082045a0c6c01b28e50566114896e822b274c5fb4109814623c2081ca5515d103f609f8143169103ee6698a5517f503de11297b480af568402b80f703022f4463a86f5043e1d749c940358cb600d4141832304f20e9cb0f40f7ab42015c59a876f01ee06e45e88315028a1b2484c40f78ede4c3c05586c70f0e24944318bd128f62b2202bd76922ca52741cc876f11065ba4443892721a6182c2d186a90f066214a5b8e30809f1ac4a4d40478ed600f401f95f915d90106020874701ee040c023845f0e8a1d9415187ab0da61a9c47487af252603ea023c103008e03dc02087ad0f5e1e8c3b287ab243a013c22c9651310a0dca027c0f705461d9402780f7314e040a027d88502b1011e3b2804f0dae013c02380f700821d1c3a2876508e6117c36986a703523592027c0f70546013c02b80fd1b0d015e020846f01ee063407b804108ba0b72027c04701ee010403c8765021252f42c296510d6635ec027805682131d940e540478eca011c0848115039738c46c241159a3e042607b80471b0e0a8c6ac8041021211c438e8d7e8213011c07b8d87054603f66ac871b1b09011e02380f700821d9407e81092ca20454c4280f7031b0a8c0ac4115822a18e49a241098552010207ec57d008f01043b280fd008e0a9402081092b1905666c48d5b0e3a3602084c0f700821d9422e8d7b2ca2621207ec4091af103de02087ab0f5e03dc11780550466083c8f140f7820603f402082a30f5a1ebc3b287ab01ee11bc234847325260b1c270829f2a92340c15640f781ee155407e804105461ebc3b287ab1a6a552494982c681ef010490e87ab05461ebc07b82c701fa1d9414e40fd8082044415187ad0f5e1eac07e81030d920ddc9498817262a1384238846f1b09040eac6804081fb03f402085a3021239c408199948213168c07e8041245a0a8c3a287af0f561d2415098bd0b2e0b1c15f850905d6385a081c5a300821d143a491af1ce103f6382860b0d92560a07bd293008103ae01f8a83007901a621a80aa808f1d143a4859a808303f4034804700820a8c3d787650f5603ac11782c30206042467a8ce519d6339c1a28cfb0dae107c337876506ca0cc4a608845114a1c7467e868501ed04263b2825906d20002081c0fd0f560a8c3d7804701d608bc5cb802305864f8490980690cde01043b287671aaa33a46a38d3b1a9663941a28d5b0dae107c0848d4f31e6119cc6b932f1ab2354c05c810324d205644528d150fd65bba084c66f05461d9420b8d510786228c3e9836506625302081c2a30ece05dc1b68d1481fb011c02082a30eca03f4117820f249e0a1c119806300be040c6aa8ce91a7634246a78d15068a4d8425484391ab64b1405592431aa205dc22d8d58820703f4107823300be018c1178287249e01a402380410eca040c13282591a86341469f8d131a8a4d8425484390dae4b149218d4102ee1c74342845b1b0d040e02080fd249e083c1198063045e0a1c03480470eca33d46728cdb19de0d1438e936119f633f4962868519e103f602380ea81ef33c4c3483c3326503ae07b80eb0396338a075c25f01d503de1518ce901fa34aa034c04705461d943699885063633ea023c2a30eca011c3699885288633ec6ad834d05461ebc3d5820d064d011e034804700820424023818d020601a4020822f01ee1a1c1a640f7845e03da0d4c34706c90636034804700821a3434c8d810e3a3622081c069008e0104081810999f61a1c67e871d19e9040e03480470082040c6bb8d7b0d0e1c746be410380d2011c02081030d0e63b4055847904860d32081c28700d219bc02087470e8a1d9434e86d7083e040c084818d1aea0f0c44e87ef26c2097c68791c71a71063638e806882130a8cc7287651b0635bc16881a91ac60d941a183471ad6075c6904103848603de07b825f1a6503de38e825f1a7101a615180410cde011c6748d5b0d1a35443438d5d1aaa03dc684904d0e8e1eac6a580691a9e635c373406980d2040c1518765078647541b28343068e1c2c6a68d1d03ae063207bc2a31ab6355407b87af0eca1eac05080fb858e004a07bc2a30eca090c8e3822f1a9e342414383e6808f0a8c0238ce90082355422280ab0d521c646ae869908f20a8c1218108808f0994020872519e9010607b80fb0082011c354847b082e) (ReplayFast.packedGroup 6 0x164046803901721c0c1c780290d9e194c8a99493051a562201cc00319021afc01480031902012c63f8c710a26023402c812103720f9499f8c830d9e306c3b986f30ca648fc01c94930e0a1c3c91287272b120e7c82a8c4480b3000c5bd8c1b05622f32001c05900062fda02cc00300b22ec44e0875f011a1bcc18286bf01225c3c488890f123623f486b888d24762ef406792c716c9033e1c6870104fa50e405693d5058902460208003060a00a4046870717f2024436780ab019e1f14105811f061208bca3f80812b1a3772067c02900061c1c5fc80910d9e02ac32986bf060a1bcc02c8bb1007a145c16b872f17d6246c446923b2cf22ef2048c0030e0e2fe438286bf060a1bcc3af80cf301a47ec5de4059800601645b2830107321b3202cc6f307321d7c001962723f602443828059301a2ef2048c1bf2bed01660018bf8800f1afc0ac83052955000e001828700b218a404880fb000e0354046860700525c7caf140d582c20246001923d2cc2221202cc09102c2016400140918006040c37d822b0122035409e91d10006330438389d481ab000c115828701aa08bc065830906be3f0206ac02900060a1c3bd98890d52032c94096908123000c115808d17b20c046188a1d02b60e3418e829702b209ac442901f0701000e081811b01aa0234069800302c2024401f81430de6274c1859517110a0f9410f8f71195d058607d8c328123035404680d30206058404841a7815a36fa0b0c6f31191057e18a83992f5d005635f801481eb16cc05540d59742040c01480d50b46172c2e280ab01ea2e5206ac04100521de408d8b9f1342040c04680d511922e5430393e70a825a8409c8061029a578cb7f8b6f16ea0c744b5413d8052040cba0813b82be02aa08dc04b14aa03ea025d4110051000e1cc811b02762b7451b876310c623dca3c813d2c76012c4b083990ee60c54bb4886d076a1844104888710e24fac001853912161974574413b87321d8caf183b5251e221c441887121ae4facafb81730e2a1a5a08dc399007e2b9c3ed9602800f1d8c00386f728320a04b128da511922ad2003cb6f172a001c54b40fb811a03ec5d0838f14ba045441f86090172559c62d8b39287265a473d4115860a5a6a07dc6f7011a088cc6a8c5b010f0e3418e822305fa1d8c86640298052021cad080fa810f30cc07d93ed125e30cc8b68c808053004c01480fb27de24bc4468c81060a0ecc1c99439072e316a014c013005203ec043821f0de602341c793ef12561f74364875d04522f345fc848323f609f45de402981f64fbc49587dd1096249447e86c9011a004c380811502362f345fc877f0ca60c1401486f30e5e099c382866d0a1a08e437386a707b6550c880411b858203ea08ac0fb21ca4fba083c51d28c103f63828707023503e637b83e30d7a3e2a076c5110155035637986f7174102360468103023d03361f180aa811b03b4055808d01aa03349878181043e2d4c5fb964f27dd033606680d502c20232066c0cd011a1dac5f585af259d0356ad0808c819b02345e68b33027e574c640408d819a320406a80cd179a04fc0468b7b01da02ac07c80fd2e82320c11592d2819b041c066813b022a2ec209dc0cd0de603b404680ab01f203f4ba0877b306a51fc06586a90776221447e88630cce599468040cd81da023407e80ab01f218a40669750820f035407680ab01f203f4ba096850732041a066c6a9019a254c5d0411581aa04fc0468b6f0df608aca8b40d5811a03f457e80ed015603e4ba08b5516662c3c38389d516a5023607680ab01f203f4ba0808d16a62ccc5aa86f30ebe1dc438380d5164a0e5c4a140d581fa023407c80ed01565d045aa870716a61d7c3798b330f8a045c5a1902712225c3a046c0f901da02acba085d3011a2f345fc87710e0e589cba2839307322ef45d8838b0ef61e6c0fb80d4811b03e407680ab0f8a18a408a80cd011a3204c5586f518b6045c658408d822a04fc3b18c812d0a5bfc619808d18b5045637980f901da02ac3bc98350d524c0a07ed60916ae32145fd813f2d0a5bfc61a8c5d19a603f4379808da51e0234c0440fd99a603f45fd8b5701da02ac5d1930f1b2e330a07ecbfb190a2d5c09f96ff18ba5a1461a960919665d7c37a888d251e602491e839319b22e8a076c0f9022a03b40f68115034e334c07e8c85027604fc6e48ba2834f03f409d876b0b6e5684640924b22e6249449688631042455a0c4c35b105104ee076813b0272500407c413b822a2fec3b585b722e624b4410968081db03f408a82b901da2f345fd876b0b6e45cc492892d30ce56bc4198821034e05e40e8812325c20622076c0fd0572045420f813b01da330c051881d2d0104ee07e82b90ed616dcb5293d12fc658541898925125e087c446813b0d82198c94081b918aa4e2c5ca413b8b6e04ec07e4161ad8a32fa09dc6c90f0a32fa07ec115161e2d5c2db813b01fa57a45a4413b81f204545ab876b0b6e45cc4928863161e50042b696b7027200bca3c8b1a822b04ec599811502be2d4a09dc0f902c217fc3e281a90276035a0d4c0f9280205860aa8115027e058407c87c5083e02040cf85ad0372288ca9183050d9631544428e6110c632a4197811704462e520cfd58d1b6505862e480f8822b03e49fd835f01f20204ba886a9179a2c3ca918305110e)) (q (ReplayFast.packedGroup 6 0x13746f184d68527148c300849107dd0a46a2b92fe832b09ec72d417f8c0a59fa0a7c5ef000502c661d916d1915026e1ef80aa803b32346028013029e02c416e801d04fa2d7404d80031bd65da42578c3d02fa63f20a7c09b000602c45ae82e905be32ea058c01d032a02c4009401d98c6026c001801d0b1e2d7200ec01d18c656f40a7817e803b56f43b1928f18c60074ade82d718c656f40bfd7a5175500763b1809b00062d74169922f02fe2eac3d0801d052248a2057c293221e5a3a04dc29f05a20e6461e8393015e2d74602809b199a081c6328b3702fa538caa4409b85a20e6461e912d0022026c5d542d1a25a081c947429f98c6301405782dd2dfd02be646912d015e0a7cade928e853f3234ba38194815f1524602829f155202bcb178c632b7a05f4181429f980a32342fe838f029e5d1c631956724650a4e14981ad106a20e4ab54207a4ea0ebc919414f829e034cad5819518c648cc8fd414f832a318c0a782d0832b06540a78cd714de0bac1038cd705d6053c14f8aa9059f0ed494797bb11050a7e66b82eb029e1bfc0578003076a221444188db21ae1f0c3e087050e725884c5785da840f0c749a193df015a000c0be8b39060e46320caccd7187a065463182eb2ed106563b9814f19ae44b460281950c1a5a24bee94ff22ee1bc44a3894f043e0a4443a8bab00fa3b9a0cacc05029e000ca5885fd0a92182c2f8817d0616065400e91bf040e2aa20a7c3932b7a0e6461e831d3002063c1678cd705d629bc3c082e50c0e150414f814f2e66391a172c3932b7a0e6461e831d300205f44ed800319ae0bac666835105ca49d2167c2cf05cb0b94ade430b980a05f40ca86f10606318c3e38102860f221444188db21ae4622181cc8d003a21848df82911755065666b8c8d180a44b40be81eb0006064c0ca8c6283d71834b4489350e725b72058c1eb191a02e438182e504fa2ce407e82f5016230120f5c1eb0f4a01049198c8d225a5c2c5d541ebae8e000c1c68c8d060607ac1c9839907060c7461e4303991a32ecba38003246644b40be818f03160c0c6668537060e17749c1848105362eaca0c830107260e643dd8c3d0e5620b4250826b13850a6e0c7827d05360ec4375804d0ca649aa183d16905de3012181ca6f28025adc09c8c0512ba5b1cb3c8c3c83d7323489694191756175c1c68a1f04fa3fa49ef838522020c7419281eb02de42da177c7631269026e04d8c8c85d718a430593c71bd50ba62eb81a105a6318c1c5870304fa00d407e82e51de602c613e870314de0ecca7e88850e761dccb108863065230f4058806d043e0c74a1c810d18d90b7e89682df110a45ec2eb81a105a6318c172c393073250e461e42df893a48cc47b42dd96ba04fc57a42d790c248ca169c003191a0e5c5ae817f03da3334602814525050b464308c04803b0074bde42cf85fa2eaa163c0b900fa1c0c03582c72852484c6de42cd871659c47b640b180da50e459c80b119310b2e340868b01950b0e604800285831d8c48a42bb9b9a176471a42b98fae11dc05541918322227215bc2bb15350ab638e95da803f480c904821f003d082e4ed80028083010410541a38082068a154c04105950036020800c854b010440c42a380824442150c04127450a7e020896a853b0104850429780821a22147c0411f790a0e02092be84f3010448b427580823b92133c0411dd10916020983084870104ab6423980821a6a115c04114e5089602086908413010479f41f7808240d20edc0410bd9074e020987a83970104c3f41bf808261da0d4c041309d058602090ee82b301044bf413d8082609a090c0412615046e0209788820f0104bb74103808243b207dc041278903e602094c881b3010453540d580820f2a067c0410f6d032e020875881231f4459181431609023619f957c80b301043c097950eb1012e38e8e26807317ec001400f815600e40078c1d17a2015c0258c870b62034c584953e8097003c5e88039015630743638fc6801f08d43c180390156012c02b800f182642c48d681ed186d003e02b876b13c62c74380878304fa08142a081ed0c0a4efc1d785452cd630dc0018f07001d012e06980398156423401c8bb50156423401c8bd101564234ad740398072595461695af037100e69e8892f156e45b456440298ef61e62001c041007202ac0018c81005201640dc804b011a144428b8c7118fe3edc3e29831188a0b2c5bd80f9179901660018c81007202ac35e80588097000c640804b190600e405586bd00b206e41f186530de62f341148aa101223fe462282f501964db49f090548123000c01c80ab0d7a1bcc046822915423fe462282f52046032a02cc0030052023430381212d425c645e68b7b07b60b4a025c029000602340258059267d023e86480aa80b30f6cb5081b8809700e405583e3267d00e60208003005202342e58a11190200e435f804b19061b3cba08417048a31fc5e6800d03722b140a182290b523d2c3fa8fea8097000c64080390d7e1bcc50687710e0e370c3f090df16f650bc00881db0372012c63883e519fe4cfc47e84e90a2a144c4888e5f01b1012e04680031902370c5bd86510d7e1bcc3af91350cc900e60018c810de6023460d877300b200e438180b90096320c38386ab011e0f6caa181070a1a1c9c1c9839f188a2ce48818b2e8097) (q (ReplayFast.packedGroup 6 0x111c055419b8b4a02aa0cac6cb0155064e2eb8626831b175c86e40038be2000a0c0c5f3000505fe249800282931864001413f8326000a096c5fd0005043e2fc8002820b152400140bfaf8a0712017c061005d02bec7f81a6815b63fc0f240a9813202b203ac17f32750076086912d100a02bc0078701017e02a4329801d01561af403a819d0bf604b41d78493224a517c0c0850d31624584321829f029201740fd401d820a02bc054801d021d02a6086912d11ee244448380a9001d041605f810d225a23dc4a380af042604b41d78195224a314c0c08c2b31624f6c0a4860b0546540414940bf815e4d0c08740af815e00f40f68003001e02fc29b8105021f0604896810d021d02be001912d021a183447b8935128e45a4a808293027e1c1413980af119d04fe380912d021a4dd4c06848103025744ab280bf00220522096c7050e0e2a1c14940a9852604b43b886510e0e55144f682ad0e510076007819d139a02a405583eb0039043e8fd88ce821b1bcc00740478c16011a082c38b0e0209f407e89d31176251c8b480fb090217840be93df070a0c741c996bd029103ee1d88a050ca60e4cad4829281531af437a8ec1122222cc1f09519043e1d7c20f80a8815f0e4c1cb95f7030250e40a440a98dea02ac28880a905ea5d6a054c07d096a01ea00ec01d1b7e0e2c82a827d020a0bd411b800f04fa1c043aa865327320a4c0968393021a125c37587050e5256dc487401d87161c049a1846b01f61c04a46821f001e09f400e86f507164eb41d887050932546499780ab015e40ec95c80a9212e043c9b88f0703b61a0c34a8478815f0c4405740fb843e003c3aa865327320a4c1c991e6815f1c0413e838b07620a343e380fb0bca4f7c1c2831d2e9e0c3a00ec0af0356003c0c6801d0bf2079c0ce8145027e0754a1c8393053104fe10396c6815f063400e85f903ce06740a2819d031a02bc0cd401d833a063400e81d5040e04fcb63401d803a003a09fc13f00cd0076103818d0ec608140f38c6502fa00746cb81aa803b538c1c9801c840b066c10385430cd608140d542df8d7a02aa16ed4bd1b890b5e1d580a485ab094c00042d388ea31f405542c5807a056c74b94768533066ca9c818c803b4a3c0cd400f801e0072103c00f040d03f600780fc8183003c0604067801e019a149c00f180d09ee007954884ef003c65b4269801e328211bc00f246508d600792748437003c4d64213801e27420f4c00f1911079e0078cac83ab003c61441ab801e2e4a0cec00f17d1066e0078c76831b003c5a34181801e2f120a4c00f176d02fe0078bf2816f003c61740b1801e2e9a052c00f187101fe0078b6c80af0df4b06404f8a86000a01ac31d0195005e3008282801f00d40078235002e013c00b86c9242a248c86b8927006a56843ae81ab27f232e4bb28c74809f0e3c30480b922a6013c909823300c6017c05b8f94809f1c0432d8b4f04f60a3403f4035809e0c2400b800f006a015c3c186d3009e08bc1b2989280af614412682ed3149013e3c18017310a568490a892f0da61c0401a800f071a04cc1b080b1292a1c1c60e908524d631a201ac0350e021bfc98a4035802e003c11a838d2f660c749a1827d034e02b49ef96711672063c8ce926b32d24cf40ea9429239d003e01a8235002e56840278eb7001e015c60e8c3b014a1adc8c78925125e42646098863111a4ef2052c0172b420dc461d400fab4208d4027800f00620522027c23500221b2400b87830da65684a5c81550f060da47914035ab42005c601803527de24bc4468235009e0e4ca1c819c808f18341624035ab42015c5da401b85fe0c145c04017846a0294c06870504fa194c1d88bad07161c04ad08017001e1df40188417006a0b5c7f1874b03461aa417a801b282d00d632980a507620e2cc8495a1002e003c248803507ee3c1c16a40358f060b7c05283af0006194cad08017001e00c4c068705071600d405f94930d52560c306804681a31c0432982772f721c3c17940bf8ca66144124870f00e1029600b95a13282029438294e6814b1df4329801700e26144ad0800f082e1a9a00bc0bf262a02940c6831d321202fc190831327de24944318653033651cc3ba83290656087c09c8181002e0e3c0828f9504ee02cc784829901a106ae3ae88230fa90346c8480d10e02194c7008c3f0929066e052818d063a642405f8321063e0c4c3ab93ef125e223449288630bee0674194821f03020aa430e821b03350676ad08bd12f4e2f020cdc38f0652087c13440bf831a0294329809d046a066c05f80aa83371bfc1fb82931e1102fe9f7818d063a02fc0cd95a105a606e20cdc6c90b56084a05fc0a50c02194c04e818d06420c7c3ab85c1017d02960c68321063e0c749f7892321ae249446d8863124e194c3ae81e9013a1bfc0cd81e72196397424980030faa1c4c05281ab046e18141fd9604833707a40c682dd002202ac190831d0eae1b24ad0878319220b940ce819b0a2e14cc00142e58f060b7e3e3816085bb1b24ad0930f0b4e084a0f4d315031a0c749f7892503d21c043c1875d0f8e23dc9a7801a85af032c5d683b12f620e2c1d8827d03b50636329961d03190b4e8588c5685a3004400942c5a5be000a15fcb392c9a50e2082c701057e041416240d981b20a8a05bc195295202dc119429f8e06) (ReplayFast.packedGroup 6 0x3f54011817320f2174c23997c520f6092412b80008043062c0078079046a3d8c90d81df02de04bc00487791e3e00840bb90790b0a172c0908026846b5434be2807902ba2104b5580092db60924000823500be003c00496db0ef239dc0e94235a062094c7ea421d951e2b0a10dc5c9001d01c637a8070842706e45f794b92dfe315a0cbca55195501fe879910680e7065c0398c2d00fe0e4cca1943917de2e64a5c81ba80ff003ca518bef03720c148bd88831116223486b88f51b165064baf86f1173232ac03e8049007e01fc16787c30e2a18c203fc0471956528cbaf407383720e64bb4917b1112222c3ee88f500fe01cc01f407f801e06e41cc917b110a21d444687c503d62fbca5182b128fa5d7c5cc8c57022e32aa039c00f03720e640398ccb0ca60c143bc860d008e041465580cb0cbe644c18981950b4601fa0f9c2e9099d07be00781eda7f607e20f5c2c3001d07a603e82a083cf01f400b41978f7206e2087d58d021d064e52a94b8831f1bccaa2418ba7f6003a0a8c60b0c1a00460968010829b36a41568f1a824f0024b6d410f8102065472840fd832e00f207cc00f049e03e43a995d681f73f9c6f381db1fbd03a60ed81e51c81039e073829903ce0bac71940e781ce38f41768e44815342d41728e50806b02a407480fb01fa076c01a8dd281fb42742ec8f9881f70a640f382ba81d303a414c81e71c7503a672781db214902a61818a2d053e02a2073c29f055a426a06bcc8701ae056ca2883970332218494e40d7990e1d8406b929d2e162e9206dc13f3001035e18e8c870ec2035c3d09517111a4eba06bcc87033202e405782bf043e591a069d52f065903060a180a3069502f60d781f88177003c0a981030a5102de00785cb0d9e26da058ce2120d60b94837404f809e043a03fd63f22ce1ffa00ec0cd0039019e11e8daa806307bc0c9401d85be3eb2009cb97041a42ea008c13f0005003e18580092b5601fc4674009801200c47188009001e034c0f681f8801f00440048367017a003c0098031003a02dc058856d2d6e019c0a886d10cfa04a413c40b78012004c0078031002202da00ec009017a004c00780310022007405bd40101630714058401d817a00440048367018208d400e80b70026143400780310a8204e48e98061038a02ec033956307521b4482f877d07da069c96a8f0d1c324a44136905c81830024009800f006215b46d68139038a02ea05ec3db002600c414f80090ada09a42868411003a00441b3854126020bb4ab183a920c2386482d86d10c6a106ca8d905c802702f4018800929f607b400940b1807a0b5c05840bd817a002401886d6817b0024008812681533e9486385d9217901466d88f41033a3d12026cdb11e8a0a4c79a40318062002400880bd009900be0d38ddc801300bc3bc85c50022002419980a900a20872054c0112d061e9c06b40518b8a00443bc833300121504302989906be001449981d30daa19fc346805101a60c24a77405983c6064a01ace490bb2393a004c7790b8a0044b7b83330f4e383c2288008805f00441af826e804f41a470f82e520d9004600885ff08c1004600880a905a25a0c017803500b227244d38a19004e51c485489fa80b3150405482d12d0600bc03080fa806b02a41689683005e17143c085410182193c01a814d05164fec1b780fd01b6039c074805908a2210c13694d6829b0b44b4180a9005e1e042a080c10c9e00d4168968301525aac07e40c18a8202a4168968307b60184060802f01f7053407d80fd829a01842e2878100221504252895d21460f541f882750f4a54d207dc95d2ccd030609c94910cd21ee44da40bb8162405c01e40b7801e5244501821b1ae2084a054d71905a102962c48577057101c60ca80ed0e5d015e1f28eea809b621436983650181007600980710316063c00e8057009a0e8c0549107167101363808027275249bc026401d814a07b49cc8071063a04fc0be801d11ba2524380829b165e12043829383037257dc05b401da2c6007418980712c5a1c0401380bb1b7d01c61c6807104fa0e12038c071063a4f7a038c0a503e603ec013838d272e46643aa8379066e01c207dc1f1014b029409687c70551029600786f301f61d7c1c6870104fa4f7c1c280fd063a0e4c00e8273014903ee0f4817d03d609ec00e800f01a61afc3798277007e09c4336894711f645a4b7180fa83d700740be81e9046e07ac5978705050107ae0f4823702fa003c3af839303d50a06af382ee809b01346dc41e98f8e0912052c1e905020292187cad71b750c2e52a800e8123024416c43078102377a181ce59153a375a087c10f029d09ee0078229003a09ea04ac6a9310a60d43bd86b50d7e30ea033c5cf00ce17fc18190f71c4a191c83f82a302ee41c431f864b1e460d8c8418565005e02540d79077029e17647c84303a0f65f6c71281a7227d04363c0803480ff007403f810d2e150606082814e807300e40bf81808107107c04142f3883e102a055c44b01550bb621080aa85d710ac05542e9885202aa172c42701550ab621680aa854710c4055429f887202aa14cc44501550a4e21980aa851b10f40554207888202aa102c42f0155020604080aa83f71ae405541e7886e02aa0f2c4250155076e21f80aa83ab16b405541c58a2e02aa0d5c4230155069e22180aa833b)))) (q (q (ReplayFast.packedGroup 6 0x97c7f38fb31fbe1e5436797ab00863f941268fdb06620d1c7ab817503ae46cc0414063adb6001202dc36d00090156007878d0f2248dc0e9821101ee3032026c5cb08fd00160078005009a1b3c02a806301ea3c4c08781131b6208cc02d807d04b23c14a2192b88227043cc2c8062821f018c087922d1b61043e031820d1e0a03d412c8f1281eb003c0318055055e6204a86977100fd018e77f80631e26003c002804d32d2496402a82870d9e0024018926b04523d1c38090131e0a09546d8845f0226557c79a887f05c619dc7858f2719160e640e14063801e0bd477f8055000a0134367825f04a636c4782944325260af202ac3091e2608bc77f8051860a2c22026c00f1e8a001401080511e8601347898f0f306a3f42028c60b1e8a00140268f1300a218a4026950d1e25014635f800f2ea2172c35a8cd5296e6584b64404d84b609941308f051b6223a477f4005801e01347a2816300a23cd41518db108260012028c005009a3d140288db100aa03d400481311dfe097ccb48f1280ab00240268f450d1a3c1400280511b620f1cb2d82551dfd01461e3800928550016007804d1e8a058c797828d1b62001400780511e2601347a281631e5e0a346d881ab1e6a200c782805504a63bfa028c00f1e5e01347a28163051a178c6d8404d801e1aa402680511e265d44a86404d8d523cd4026820503ca3d0488b8f2e80a3043c1308eff02a23cbc03183c729221aa401092db0d1e63c4028857904120d7a0a8c1db31e236c2087c71b1e8d03d60078163051a0a8c797933b1e69001e007800701ea00fc3e2810f0c06054437b82a9173105463798006821f003c3e28073169a1bec37c8b4103ce2bea003c00701ea00fc00780211e1e1f140dc8305021e5c143cb410f801e2b8401087950ba6043a003c031000e06e2091c12d03d103d607a803103721d8c091815f073258cc10f94190de61bd45cc8cab22a604e60398b4c82472954616411180e629fa07ac0f5037218cc93d88f881eb0084314803103f2168c04a80b7aa4606e204ac00f0ef606e4442888b11fa23d488e8631020a04b43058151326e000c1a0817d019663d432789a918ad00c60c4800f023e00c405b80950b5203d4793908f0b9656340888e2b211605c42c28f6881eb003c04a80210266047c2d48031016e03d47a08141024604e45838bd10d7e430c3c886cf17a61c1c6e1859516c205845e44139823e16a431483970c6623c40fc88db017a274c5e04123823e16a408f80812b1a393207ac00f0042047c3ca85cb021d02f618e980102fa513c09f403180624acc0104031812a18a405e80f5006204fc8c54031812a18a405b811f29a600c205ec0bd01eb025431481f8817b02dc04a8629023e534c018812d020a000c625838d231500c6314860d00623d0c7ba81712472393a05bc11f0042025405e80f5027202dc0409182816f003c01080bd06be0d0c1988095072603d40aa81a124a204e42e580b71ee6063c8bc816b02463e8a0c7c2ab037103d6928839301ea16a40dc835f0686589c05b8bf0817b025408f80bd0b5206260dc817b8f722fba05ec139012a18a4099817b0c1a45e431681b911f22234bd3923d17762d8c05e94e282f7047c0c7813902f5048e0e88123031208820bdc00f012a18cc479881f02f6172c040418f823e04cc0b581550662068409c8095211e3e8c31988f3103e05e4091822110522054a5f416b812a18a405e40f7853a43c411740ab8156406c13182611bf2481c19c40ab84ae09541298e51240e414a04ac03d012a05ac08f8081032a063c0078195060a0204379872f1226212445380f70156038cc2b8b628157075406680aa831f047c5f781d52b1a05ba04ac00f02d604cc19887c50ba60b9c04a818f0c061934305830503da457460141ed860a1bcc93e418f801e038c09981550662174c3e282e7012a05ac182818f2972300c789870724d63d1a0c7c3050de61cbc0bbd88b122105ceba8800e82df003c0b7802082d704cc08f8331037264640b58155160e0504007817303aa06540b18f4482e7003c3e285d305ce2f4c5e88095031d05ae09981b906622f44379800f0c06047c010816b03aa02040ca958d02df39443ca8e4c82d7003c3e285d305ce19345e9809522bd04ce1af80208223003c0108795212207941499087222e38aa071c073161900a610c82408043003c01480e30042047c52a8110825f37dc099411180420d2457990310e0e49ac83e40e38d9e5c4a014c02920f2038c088906c81c7003c0f7802901c6387ca5e93fb289647b4a7940e3801e04bc0149079051a41a496c80e301e64fec0fe412f801e00a483c911f2b1a387c14682a320d241b43468001066a002497e4111854606ac70f97db20d100a600781ed001e0444097878f20d20024014412fa0d241ec0ed958d1c3d044688b8e1f022241ec132825d206248c4000412189aa0562088c00f00121e3c088816107f90446010821c8053008410e8161061d009e20e80092c0d008e0ea80f5007d00860118e1f0102003c0118e1f0042009c00493fb0b965c4c0b597c52a1a41e4367903102ee3c7cb6d87f504960b547ea4027801e008c70f8f6302ea172c83c40238046062c007958d243a4a4c0fc97c530926154a7981e100521b3c80a4023801e044490e91f32b1a48b488c8f1f1ec6) (q (ReplayFast.packedGroup 6 0x74422f818b00b10006075925903a2062c00080831652008402580fa8003000407580f301e21c4492c81270f521e940c594ef008a08bc3838b4f172e09f48c5925901e2031460a816d039103ae075818b309103ae075812b29de087cbd6805f020e0744354814d02962bcc564811f0e0e0b020a5c18b001205440a591d1007d052e00485a90372052c6654151807a16a45f7414d8256002402f80eb2f5a528c08381d10d5205440a687e111ee4c0c4788bf12e2a047a0a8c1d10d52062c17b40eb825653bc90997ad024e1e943d480eb031600240a88199245616a4118415183f202e403583a103f903ae095822f29dd017e02f80eb01f600840c5940f0163038405840eb8256049c3d294bd00be03acc788dc481d708bc0c581270f4a07443d384ab004203b4a5e8af7051208541d680691fa5017ebed800902564bf4a77404b83a214340758151034e02ac02f826d00950546837826d183d052e0a59501029b182c306862b020a008422b8150829749ec4a7412b83165432094c2e903560a8c010902d21ee381a092c18b2f8904766a493b0820f020c08e40ff860a31ca014d1a300525aea07dc0fb00d2069c70d40fba0d60a7c71040eb85d20ab471040e9a57a008202cc0d90b3a167c02c810481c3038470e828d20c903860d582a31c3502a690d8a7c80bf00840d38e0680a3014402f80a9016903763b0876301c502be010814d038a03aa055c1a705d23872054c2e501fd01d694e82c480bf06ac1468e0c80a3382c81f82a32085013e50d804f00d2069c6f08e0b04a637d2027c043000e155c02f4027804e07cc50d404380120012013d019099e0a8c06e4025867e0b2a002c043000a3d740218027004248d400291ed004a01360548124804b00841af8043004e48d4012800523da15e401b836d015603ea01bc33f0471009e0028021008647b4787802501c201440878f5d057219fc083868d06da1aa4026805f061e02bc6f38df904a63844c158074804b014401080431e1e009436a810e804b0084002804301c203a491a857d004a534c20e402594a647b401b802507a60f1c1e8835f02ae009c086804f01e6063401a40e9804247b491a80a923a60492070c21b01c102a607480a8824b38dc853829321290386021800501c200248f68f5d057203dc0aa96070c065ea432640e1801203dc044810f0d5219bc01091ed06da3d7415c812b0d0a1a343d881290c9a02bc0528e531bf20d7c0aa829705b6049419881af0682374ccbd80e0825703dc1b68089021e1aa48f682b90d1a017c0578df91bce094c708830902aa0e3c0b141299c6e403c02f825931024102092c201040648dc6f34075a3da0db40ab96f300be01d418740e19b8e0a347b940af851a392c070405580aa06e202fce370802403a02ac0cd013631d2028c043000a0024010810100c647b40ca8e5121860a8c14690b52b22429a026c08100463932021c009000a48740928051000a010c0578df906d600840268e1104a6379c02f923727c2484ca2b822f00aa55a40a58201041e38dc0d081b71c0a060c6ce40af824a0014010830906da0d7c0578154824b01440028043024a0db46f381551bf2094c708950d02ea0c22092c051000a00841af924501ea612c09281292f320d72070c0211fce48d47f24061951e00647e54051800a014492280e10012612cb6d812b0252092c11c81250226509a028c0050086002402881d70106022417091c500c261440b587a50f524a8c184406183ae0b840aa830d010601843d3805a80c3008419f808300c211fc0edc0630551075e17096db0495003e15b800e82a7054c00740b5816a003a07fc0ff001d074e173800e8383070400740498092003a0e8c933001d072680a800e83872f5400741a59da6003a0bad857001d05c6c1a800e82d75d240074163aee2003a0afd741001d0546aec800e826b57fc0074131ab72003a093d44b001d047688f800e8227172c007410f8f2e003a080c791001d03de3e2800e81eb1dec00740d98ef2003a044c777001d020e367800e80c71e4c0074051801e47146f38e1104c239443678051238a510c15e92cb03920552026ce511bf2096c708404380c6010c099800f0ef660d4a864043808601347fa806304ba414a026c00f00c6010c03c80050042020c170804d03ee092c84496db0ba211fa026c063000a010c0418133004201e4007833f009a0186a2c806121120362041d05304c647147e54063801e010c00280210f2a1b3c031813301064714a219581068e0d0c07b8fcb204240e407a801918ce0af416c80892ecd03de1708127049503d682881751ebd020e007802102661e343ca8ff50612020c0e9807d05f20944883408380f2422415c858d264e388a031c043000a020c12a811f00120db4031950d1f95020e12a80210086001435286a9181e003c354879101ea1cbc946808325c503d600786a90e5a1c1436790d1065e218c442917b07261c1c5d48a1d165e3182041d30f02c20552021c2590085018e007815500f21f142e9860306da19347f281751eae04942c897790571016e486800e8087002400296db001e0014021806100b6040417a802104ca097c7f38fb30f2a1e34367845105924724a219581049a3f947f08fdb1f7203541988347026a3d5c08e817503ae0692021c05b00c6003c080802104ca) (ReplayFast.packedGroup 6 0x5bacb64400b8066022408780f72a1a07e4a7d82c70012023c1fe82d30132008c02f86930015017e0048089021e03dca7d80332a1a07e416383fd05a6023c3d3805f014a37540c0811b006a07740d88b39031902661fe830f20920654853405f8002022408780f729f60024019950d03f20b1c1fe82d3011e534c3d487a70f4a043406581a3006e0d041359987326e078c954817d26c6038408f80df05b100ce004803280b3355cb4940338112043c07b803300be534c02c80f703f21ea43d380a8812305f4732813e80ef0c140dc4059882e016202fc0330112043c07b805f2bca0f1427f84fb01f21a8202fc0330112043c07b83092b1a017c09981c52da1017e02f807720a606747084077834e081c70a405f9c26414414c905680670004044810f01ee017c0fc808f0f4a01dc0488343067e1a4c01b86990a6a0414a51809930024dd40be84810bc2238449b803324cd026687486e88123022408780f703f2023c184822f1bb101de0008089021e03dca698059068e542202fc089021e03dc0fc808f2d56534c20b96c900b2046405f403381ea043c07b950d010200240118e571c260b7ca964025810602441848009004a004c016caf9005500760ea801c805702046d98da703aa2de2012c025000202640158091045e0c24041810101ea1d5c0198077062e0d743a78687048a027c016808106fe017c5af407780020244117830900ed00ce0008091045e0c240198077868601da019c0010056020ca7d851f03e2046404c8091045e0c2408080f5062e0d7412380331c023a0cc19802d132500960488001061208bc01280768133000408080910056002411780830132051c08580c5015e18240328159182e1344026868d01c6106c10440e39c4602943269354815f042c117830901ea02bc99281f506ba078cb8640c5821604846cc402b812200ac714808307fa024401580c50c0608bc18481c111d601343468076805708bc184808303f23e84475940107fa004c0268af90d1a00aa048c0090002020c08080ed01ce3e84475807f052203d41fe804d0d1a19fc048831d021a0d747f18c990216059c075819701c503ae1fe81d50102037404d8e38812343cc03f976d01d60c5c0ea8091203236cc14f8f3081db058438181f900fa0122048c09102820e5c09b40eb81c6084c09d81b881d3020c34281d90099039e00080e702020102073c0832a1a53ec1638009018b020ca7d83fd009a1a3433f80e1021a029408280230102031472a860d01f9038601194fb2a1a462c80c8317051205a40408397018206e206fd22b273d03766d988c51e29031604080231b6502c61af80008143038c52a8138803701fc03980b10036047c07b829507760b6444281172456622a00dc0b102aa01cc06e8fa121e6031477e80f7077622144198863118e622c0d6832f0de202843ba801700360a9c0bf9474818b087c1dd888d110a1e8441996450de23712058c15500e608bc77e80190776221441988c7311606b4378920d014207ac00dd46b0aba07541ed88ae80270554143801300360c2418080c5016201ca062c22f234e3bf2058c6f731165c2200dc013003606ec08f401b83f2055400981b901620a1c111832f10ce2404062815f061208bc77e801b24fe54b2062c32f10d223340dc81d528d607aa058c1f9016202040ea821b033d02c60af8bd31b862f42009c01301623a9c06e9448816302c40c9811e81630bfc143830924ba52e41fa86bf1676069404181d50276038a057c001063a0e4419f8341063e07e48798285015e1bfc02440af82aa217c0168af90055013600082b9246a039c02640ab8552483204dc30f019a026cc9a405f872e2c22025c579216501160e28ac6804323c4adf401d8de60072000c001022656340c5950d009600840c5805f03de011416390490102381c07680fe808b08bc0228e97060d025e517822e811f4a4c90e94f281172954564405f8002044c0e28021009706140004045845e00645478fc080270f3409b83530371003692c93a88003049c3d287a90002011400698510096004ccb492770ddd012e000800d30a207440c580090612012c02f808b0336023c05780ab012e2df4094902e815f1a3436a40aba97a02c405580e8811f23a417881c701c1022e0008309001a6144045902523965e5a045c1d1000200348cd908130a2049c3d2808b0e0e5bf45c0408b8612022a02fc00903160c240e881b900be2abc045c3052065017e004818b007e012c18481d10d52071437b82ff0239012e093800d00020364083813d0f4a61440e8919b0ea61ba2006c001024e1e9406c8125001a041c15287530481003600686d503a10036006804b000207440c5868700be53ec010405f8612307c17490730e3a40ba006c1250002049c3d487a503a2017c041800d2abe23a416e405fa87a04ba006c1270f4a1ea4a2e804b008a00040069969037a0aca006c04b0162002409387a525fa0ff4006818b1b8a255cc9784cd015d012e000818b03a20364346804b0b1a5f14152404b8002074434681270f4a07fc120404580020744078804b008a017c34681e10391017e022804b01b25e6c5ce404581be03c400081d103160024022824e8097037c078800103a2062c06c800902da06a4022c24901061a34c8a8b290116023a000c0eb03be03ac079805f0002))) (q (ReplayFast.packedGroup 6 0x1402580090002528c379803d0b521f545cd80c313a623fc39e8739111a23c44a386670e122c242d48b9b0a761f5440f83bb2796029c947817905f618441cc8186800b05cc0048001007a0714a7d8004806f2d8417f8036809703640b8400182e60002022c31d01b645ac05e4043801206e42d4946d22f2232c289890101a631d2000c009000206e402185a90126028ca3388f1128e584c02392e28087000452a8c8680730e2c18e80f7005609f49ef82a12426588cc1e40378102065405a40258b52009443280a30c16041440e8c0b326d00060048173000200fc05881150de6035c0fc4035b0d64a74a8b400181620004a9188871116207c47a8179281618cc317815d020a07143058113326d000600481730162168c2d480a12a462214000886313a644cc197821f22a6491a010c8c901460082017cc030f722f4a016cb4f0e0250e41d1838b04fa441c5cb402b8e0209f416640258b52042431740198b5203f2000c0950001005e0e58000801f0404000400ba46a0002003c0090002003c00b800b0106563491a83fd05721a340038019005a00ac0128e0b034e4102016d00f034e37d2015c0070016020cac68017001e0ff407482591c6e1c7471f40198002001c00592350106563400b800f07fa0ae43468e392022006412c90428033000400580832b1a003c1fe9235002e0ae43468024800f000400592350106563400b800f07fa0ae43468035000e006414f8e13004b0c24883945932d239ec0684019800e002c041800f2b1a005c354816f01020c3a003c00b0106005c03480430aae001a007c001001e0094004800b0106563491a815500fe004c00c802d023d003e000802f004a002400580832b1a48d40aa807f0026006457c802b001d0066012802f0c0200643819395026900be01281f8804f01cc57d40198002002c0418009002e5634080923503f2055403f8013022e08bc57c802b00310096000835f000200240058083006e04040b081c70612005cac692351eba00e400c8025068e009a00cc309151e0064030802f034900e6000800b010600dc0048f5d0202058409091eb038e182400b8039290a1bc404282450002077400594a30612005c041958d246a06340c085910292009454780612d26011201cc0010c1200dc004800b01061a143468f5d020264540b081c70612005cac692350982040cb7e82852f8a070c2c88025151e0064030802f143500de000800b020205841848009002e020cac6923505721a3404b804e802f0024000800b0106005c354923502320324ac6816507fa014401a81d9221a01dc000835f010648d435480370072075491582b5226d00e60008e3904b240441a18fba806f00040419235069202040ea8e38806b0c1402a4017802e00e401b40178096000400581190de200d43429375042e020cc8784fb2bca44340808017017600da00bc001001608bc0808017010656341c895211c0201941af827f00a60a3a025c00100160c24041850d2b1a48d4354804b00ba08bc0268fcd051a377202ec04b00160c2428686a9045e0134000800b0106046401a84fb047e44340808fcf1f8a085c26591eb1f92033c0c085d91ef207740d99870809b49f4584404b806a01dc117800b01060c24346958d151e000491a81d5143500e6000800b0202058201ac1190016020c03695e5006a00de0aa8001001648d4041811900da08fc08095e5221a24fcac6835f21e6004c74180250072047c088800f015a0b645448a55150900d600086ff0ca602740058101011207c4122816123d1002e000800b00c600d402d8184806b0004005805f006e018c01a805b03f204b430486070b46026201bc05f006a07e404480370f660e340268a710002002c031804b00b65632025c0010016017cbe28035006e02c40fc838d009a0234a69805d044a15043d9822d050a4c4c24080630096016c03a85350b460ff404f810480bb0224a84404d8162017c00581f9006e0e348c597c5006a0c340d987b3045e534c044857d009a16141ae8e230d3e06fc0019313209e1ed46ec404d8002002c02e80b0806f00040058063006e033a025c479009900de02f81f9007600dc01a822f00be5f1418681f91bb200ee949921d29d900de00080b1067e0d0c01a800b00be5f14044803707020e0c32982670db6012a01bc009000200d405883470de2002c02f85a3294600ec03a93cb0c16026c01b93f4813702243a985790d3900ee000800b0b46018c058803b29460cfc3788699044a14d4141807b288a0f6c23c809a80f706e403b969280771bc403d8535294600ea03dc001067e022432980ca80bb15e401b403b91ee2e6c44280b6806b000402f81f9006a0d7c18e803b036a4f7a01dc0010016017c0ed81f8806b0024000800b00be07e403181610002017c005835f03f20e3cb5580892a1a00d41fe929f089e023411680d5045600ec02e807a806b0004005805f2a1a0d7c8c581f9071e5aac03180890226563402685790b0a15f420d803706ba3c2405992b90552661c09681b5006902163d980850399027e02388ee8133528c90680990c1a4f2a04cc03f2cb2026ca23405f8436002e000800b06bd00ce1b69152801700cc044810f01ee1ea43d387a52a1a51740fc97c50012002c02f915301720b1c1b681cd03ba149202fc00b0112043c07b81f9011e) (q (ReplayFast.packedGroup 6 0x600180010017007400940018006000400e8cd48003007c00280010016050c01280b0803f000c00dc01d15e5003600680198022006c00380050032000c2d1801f004600540098cd5028606ec5d4802119721bd4aa9402180fa008200dc011000e001400185a3003e006c011c01515e5006e00885a3003e16a43dc8012801b00340898010801b001c008801b1c5a007c1828e130612003492c926b005a46f200dc00500060054008801b0726007c18283991c2630eca1c83088037004400f8005000600541cb8c60801f003c05540098012006a00fc00f03a5006600494a2802700246654007803a000c0038c8a8007000c00e8013003200140078ac902c2002400781b9028601040918043190d0066004801d00062b240dc8005166a004c33787630002008c354801f0b52321c03e802118ea4b8cc888b3701de622c49a873f044e0f7400c40218e06012200fc0090002002c00e80030cde008c38381550372001459a8145002607e40498f4d0de24b8c935802907ee446c06e4003800a004c00e80d90162007c001802b001e00243b88707004200fcba28c57048632ac01789cb004d00be00785a3021e1aa437a82c08043050c01085a901ad008638380a3110a251ca178393072e0084a1c815a805707e4001c0b10006004c00e81752c4e0e4c1cb9439164d009e00496270726082cca1401f803a000c54280050cde004c383800f01ca0b040b0922a8007002418281a100e600140a280028027002400f80130012007c0138005003a2bfc0a28b7f2a5a000a00fc005005600743b1801f28922dc200fc02f003e1c1c00e800500620e4c1cb952d006a050c019403580021aa400e80050ec64b1c54d403380021aa4002803304462d7c022803502a61bc41604033ab8e0cba018c7070ee2031c3df82fd128e252454d88631212050c195832f0e7e0984aed402f803e1c1c00e800516fe2c24564814300021aa41ac402b8e0e00740028315047a456c90f8b7e803f002438380050372007c18a839900cd007e007801f0d52016c0fd401f801200ac0dc8707000a1d8c00f802f258e2dca017c00f048900ae00498ab0371007e00e80050056007c0048b8c8057002400e9246803f00240dc87070ee257b45cc8c2d010e315a007c00f0001007652a800480331dc400c8763063214ec3a14019928e241c38387bd0cf219ec279806f047606441794005803200140038c02800b002400286b5003a00f433780192946013cacc9449072e2ed400f8b6880471b54000401d80020024a518629003a006400286a9001e07e438392c712322da40b08be6803b002400e80010032528c5b48bef023e0754041944918050076000800900320014354800f17de007408f81d502a2020c0278397003f00e45e0401d80322ed40048773000a0e6400c8bef0b460c1402781d3033600f400e8bc1312a53f41359216803b001408b89cd0eea073a00cc7b90009005e0418000800b00245e88005037200043798017019a020c5e9817713f9005e5e886f300020014008808317a63be4a4b89fc8023000400386d4800b00245e8800517a6047c0dc800101060072002c2ff16c201f417f830516c2000400782a1000a19bc00087e10daa182c008803d0c1a04b40fc4011801206e40988057179100161828bd08003000408f808b0032002400b800502e600cc008401980120004553811f24ce5c2c52a8a9a802f0004915811f002e2b2415a86bf24e1005e004800101b202c49158005154e047c00483051b16201449a91fb14aa0e4c3ee916905b22b6c5708071017a05c457640118e0602e41c7860922a60734a5d97c529a6484c03583a11d05000e00d81f8800305cc00480010006050c0dc8763002202841828a552a465a4c44286f510c621d465580b9003e543459c8c5680230024000800302861d8c03d86f70de62e62001c0b1001206240b9803d0b52000c0038bd30d6a1c1c00b8919008e2f22001c003002205cc01e85a9072e00640038bc280331ad438380171232011c5dc401792da18ba008c173007a16a4002800307260c740489800800b05cc0fc400382e607e40588003000a05cc0018017061200f40088b6105fe044c82b86bf0099004618483052c4e0ee444588f5281618bc30580110dee044c02c401196d6044c082963e800700240b9803d002e004400c951323ea00c409681050c16000c0a797c51e4900660b9803d0a1a0714089805b011e5b2423f804f07b61e7c01740118ee2005c0088022802f002400081730032001c0c74011871e05cc01e860b0c1a04b40828011000e5434be2918b0076005c6f9402382e600f431788f9111a45ec0038bd2800b03d4011830901020654ac68037060a3852000c009000a02c4003804b000250e401583932946087c02791e70de64a3c5e9404f9806589c5e84005800203640028171009e014c089805080a7002401e85a902f5014600080d9000a05c401e804f0096014402980090d7e2fba029c76100a618548fd40538d7e2f02028c0091e960554003950d29a63bbc019906710dd013e004800101b205c401e81b90b5207e402781131e9601441b699452a1a415a028c0d9021e023c72b404f8d7e2f42011c0090b46008c07b810e8097002400094a3009a1bcc02581b92e162d8a026cbd116d21bdc180800917a2528cb49404b8d7e) (ReplayFast.packedGroup 2 0xe004400b8003000200640008005004600540608012800301e400880170006002c00d80030ec200040068005000e050c00495250c06001443188f7065e003c114822300422ea2004c007000a548c4428863065e08a412f800916b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38003 : (runProg 6 (evenMask 217) (s38003,get4 s38003 0) p38003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h96 h107 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨Z811,Z4415,Z811,Z811⟩,⟨(R Z1761 u114 114),(R Z5401 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u126 Z2388 126),Z6818,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u20 Z161 20),Z3613,(R Z7765 u28 28),(R u20 Z161 20)⟩,⟨(R u117 Z1064 117),(R Z4743 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R (R Z5626 u96 96) u114 114),Z1871,Z1871⟩,⟨Z2643,(R Z6907 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z340 7),Z3780,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),Z4935,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7096,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z615,Z4083,Z615,Z615⟩,⟨(R Z1495 u125 125),(R Z5242 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2222 107),Z6682,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7326,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3437,Z7638,(R u65 Z21 65)⟩,⟨(R u20 Z866 20),(R Z4463 u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1819,(R Z5441 u96 96),Z1819,Z1819⟩,⟨(R u107 Z2434 107),(R Z6844 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z247,Z3647,Z7806,Z247⟩,⟨Z1103,(R (R Z4785 u76 76) u90 90),Z1103,Z1103⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨Z2662,(R Z6949 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z4966 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z6214,Z2061,Z2061⟩,⟨(R u56 Z2891 56),(R Z7133 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z652,Z4224,Z652,Z652⟩,⟨Z1574,(R Z5286 u114 114),Z1574,Z1574⟩,⟨(R u107 Z2241 107),Z6730,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7384,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7707,(R u1 Z38 1)⟩,⟨Z954,Z4523,Z954,Z954⟩,⟨Z1835,(R Z5510 u96 96),Z1835,Z1835⟩,⟨(R u80 Z2490 80),Z6864,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z297,Z3691,Z7843,Z297⟩,⟨Z1125,(R Z4824 u76 76),Z1125,Z1125⟩,⟨Z1956,Z5763,Z1956,Z1956⟩,⟨Z2680,Z6988,Z2680,Z2680⟩⟩,⟨⟨Z453,Z3879,Z453,Z453⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6422,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2947 57),Z7163,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4284 u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1672 1),(R (R Z5334 u90 90) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2269 107),Z6755,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7512 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R Z7739 u28 28),(R u65 Z70 65)⟩,⟨(R u20 Z983 20),Z4643,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1855,(R Z5572 u114 114),Z1855,Z1855⟩,⟨Z2576,Z6888,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z3739,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z4862 u76 76) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨(R u117 Z2758 117),Z7025,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4017 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5195 u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2164,(R Z6542 u28 28),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4343,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1724,(R Z5361 u90 90),Z1724,Z1724⟩,⟨(R (R Z2320 u46 46) u61 61),Z6798,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,Z7547,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R Z7595 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z4427 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5418 u96 96),Z1765,Z1765⟩,⟨(R u126 Z2394 126),Z6830,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3617,Z7772,(R Z190 u84 84)⟩,⟨Z1077,(R Z4749 u76 76),Z1077,Z1077⟩,⟨(R Z1897 u53 53),(R Z5636 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2647,Z6919,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z361 71),Z3787,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z4940 u90 90),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7108 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5252 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2226 107),Z6710,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7348,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,Z7684,(R u65 Z25 65)⟩,⟨(R u20 Z879 20),Z4474,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1823,Z5462,Z1823,Z1823⟩,⟨Z2454,Z6849,Z2454,Z2454⟩⟩,⟨⟨Z285,Z3661,Z7812,Z285⟩,⟨Z1108,(R (R Z4791 u76 76) u90 90),Z1108,Z1108⟩,⟨Z1937,Z5709,Z1937,Z1937⟩,⟨Z2666,(R Z6961 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4974,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),Z6350,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7141,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4235,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5298 u114 114),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2255,(R Z6738 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3203 126),Z7392,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7715,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4547,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1843,(R Z5516 u96 96),Z1843,Z1843⟩,⟨(R u80 Z2499 80),Z6869,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R u7 Z306 7),Z3710,Z7851,(R u7 Z306 7)⟩,⟨Z1129,(R (R (R Z4832 u76 76) u96 96) u114 114),Z1129,Z1129⟩,⟨Z1961,Z5772,Z1961,Z1961⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6995 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨Z1376,Z5013,Z1376,Z1376⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6493 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2952 121),Z7167,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z695,(R (R Z4292 u90 90) u114 114),Z695,Z695⟩,⟨(R u65 Z1692 65),(R (R Z5341 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2274 107),Z6766,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R Z7743 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),Z4667,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1859,(R Z5590 u96 96),Z1859,Z1859⟩,⟨Z2584,Z6892,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z326 71),Z3754,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z4877 u76 76) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7032,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4027 u76 76) u114 114),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5202 u90 90) u114 114),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2177,(R Z6566 u28 28),Z2177,Z2177⟩,⟨Z3018,Z7260,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z746 71),(R Z4371 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5371 u90 90),Z1735,Z1735⟩,⟨Z2334,Z6802,Z2334,Z2334⟩,⟨Z3355,Z7560,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z7608,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4440 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z5423,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u63 Z2411 63),Z6834,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3632,Z7789,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z4772 u76 76),Z1089,Z1089⟩,⟨(R u117 Z1903 117),(R Z5657 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2652,Z6925,Z2652,Z2652⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3827,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z4945 u90 90),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7119,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z632,Z4199,Z632,Z632⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5262 u114 114),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u107 Z2233 107),Z6719,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3115,(R Z7360 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7692 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4491 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1827,Z5481,Z1827,Z1827⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6855,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3671,Z7823,Z289⟩,⟨Z1114,(R Z4799 u76 76),Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R Z5726 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2671 56),(R Z6972 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z4981 u96 96),Z1341,Z1341⟩,⟨(R Z2081 u120 120),Z6374,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2933 57),Z7148,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4255 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1605 u127 127),(R Z5319 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2259,Z6743,Z2259,Z2259⟩,⟨(R u126 Z3207 126),Z7494,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,Z7723,(R u65 Z62 65)⟩,⟨Z969,(R Z4567 u114 114),Z969,Z969⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u57 Z2509 57),Z6876,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3725,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z4842 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R Z5823 u114 114),Z1966,Z1966⟩,⟨(R (R Z2713 u114 114) u120 120),Z7003,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z3895 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1385,Z5019,Z1385,Z1385⟩,⟨(R u121 Z2128 121),Z6506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z7202,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4308 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2282,Z6773,Z2282,Z2282⟩,⟨Z3323,Z7520,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R Z7752 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u53 53),Z4702,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1863,(R Z5600 u96 96),Z1863,Z1863⟩,⟨Z2619,Z6896,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z4887 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,(R Z7043 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5216 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2186,Z6614,Z2186,Z2186⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7278,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 Z788 80),Z4379,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1740,(R Z5377 u90 90),Z1740,Z1740⟩,⟨(R Z2344 u125 125),(R Z6808 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7579,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,Z7623,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4448 u96 96) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1802 107),(R Z5431 u96 96),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u107 Z2428 107),(R Z6839 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3641,Z7800,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1099,(R Z4777 u76 76),Z1099,Z1099⟩,⟨(R u117 Z1914 117),Z5670,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z6929,Z2658,Z2658⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3831,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1245 57),Z4952,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,Z6162,Z2048,Z2048⟩,⟨(R u56 Z2884 56),(R Z7128 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z647,Z4207,Z647,Z647⟩,⟨(R u63 Z1560 63),(R Z5271 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2237 107),Z6724,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3119,Z7372,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,Z7700,(R u65 Z33 65)⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨Z1831,Z5492,Z1831,Z1831⟩,⟨Z2485,Z6859,Z2485,Z2485⟩⟩,⟨⟨Z293,Z3677,Z7828,Z293⟩,⟨Z1119,(R (R Z4813 u76 76) u96 96),Z1119,Z1119⟩,⟨Z1952,(R Z5738 u114 114),Z1952,Z1952⟩,⟨(R u20 Z2676 20),Z6979,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z4989 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2091 57),Z6398,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2940 57),Z7155,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z685,(R Z4267 u90 90),Z685,Z685⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5329 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2264 u43 43),Z6750,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u63 Z3230 63),Z7501,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,Z7729,(R u65 Z66 65)⟩,⟨(R u20 Z976 20),Z4623,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6881,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3733,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z4852 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,(R Z5855 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2746 117),Z7016,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z491 u90 90),(R Z3995 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1391,(R Z5036 u114 114),Z1391,Z1391⟩,⟨(R Z2157 u46 46),Z6518,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7216,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4318 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5353 u90 90),Z1706,Z1706⟩,⟨Z2310,Z6793,Z2310,Z2310⟩,⟨Z3331,(R Z7529 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R Z7759 u28 28),Z141⟩,⟨Z1054,(R Z4737 u76 76),Z1054,Z1054⟩,⟨Z1867,(R Z5609 u96 96),Z1867,Z1867⟩,⟨Z2634,Z6900,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R u20 Z1187 20),(R Z4921 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2007 71),Z6018,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),Z7064,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4067,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1484,(R Z5237 u96 96),Z1484,Z1484⟩,⟨(R u107 Z2217 107),Z6642,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7309,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R Z4399 u114 114),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1753,(R Z5392 u90 90),Z1753,Z1753⟩,⟨(R u126 Z2380 126),Z6813,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u114 114),(R (R Z5403 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2390 126),Z6822,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z163,Z3614,(R Z7766 u28 28),Z163⟩,⟨(R u117 Z1067 117),(R Z4744 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1893,(R Z5627 u96 96),Z1893,Z1893⟩,⟨Z2644,Z6909,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z341 7),Z3783,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1199 20),(R Z4937 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),(R Z7097 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z620,Z4091,Z620,Z620⟩,⟨(R Z1496 u125 125),(R Z5245 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2223 107),Z6686,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3439,Z7639,(R u65 Z22 65)⟩,⟨(R u20 Z875 20),(R Z4464 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,(R Z5448 u114 114),Z1820,Z1820⟩,⟨(R u107 Z2438 107),(R Z6845 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z268,Z3649,Z7808,Z268⟩,⟨Z1104,(R (R (R Z4786 u76 76) u90 90) u96 96),Z1104,Z1104⟩,⟨Z1931,(R Z5693 u114 114),Z1931,Z1931⟩,⟨Z2663,Z6955,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4969,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6245,Z2067,Z2067⟩,⟨(R u56 Z2894 56),(R Z7135 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z657,Z4227,Z657,Z657⟩,⟨Z1590,Z5290,Z1590,Z1590⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,⟨(R u126 Z3200 126),Z7388,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7708,(R u1 Z39 1)⟩,⟨Z956,Z4527,Z956,Z956⟩,⟨Z1836,(R Z5511 u96 96),Z1836,Z1836⟩,⟨Z2491,Z6865,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z302 7),Z3696,Z7844,(R u7 Z302 7)⟩,⟨Z1126,(R (R Z4828 u76 76) u96 96),Z1126,Z1126⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨(R u20 Z2681 20),Z6990,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z456,Z3880,Z456,Z456⟩,⟨Z1372,Z5004,Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7164,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4287 u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1674 1),(R Z5335 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2270 107),Z6756,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7740 u28 28),(R u65 Z71 65)⟩,⟨(R u20 Z986 20),(R Z4651 u114 114),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1856,(R Z5575 u114 114),Z1856,Z1856⟩,⟨Z2579,Z6889,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z322 71),Z3741,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z4863 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u117 Z2761 117),Z7026,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4020 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5198 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2166,(R Z6550 u28 28),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4348 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1726,(R Z5365 u90 90),Z1726,Z1726⟩,⟨Z2323,Z6799,Z2323,Z2323⟩,⟨Z3351,Z7551,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R Z7596 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z828 1),(R Z4431 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1787 u43 43),Z5419,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3618,Z7777,(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,(R (R Z4768 u76 76) u90 90),Z1079,Z1079⟩,⟨Z1899,(R (R Z5638 u96 96) u114 114),Z1899,Z1899⟩,⟨Z2648,Z6920,Z2648,Z2648⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3789,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4941 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7113,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,⟨(R u126 Z1535 126),Z5256,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7349,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨Z882,Z4475,Z882,Z882⟩,⟨Z1824,Z5465,Z1824,Z1824⟩,⟨Z2459,Z6851,Z2459,Z2459⟩⟩,⟨⟨Z286,Z3663,Z7813,Z286⟩,⟨Z1110,(R (R (R Z4793 u76 76) u90 90) u114 114),Z1110,Z1110⟩,⟨Z1940,(R Z5711 u114 114),Z1940,Z1940⟩,⟨(R u56 Z2667 56),Z6965,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4977,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2078,Z6358,Z2078,Z2078⟩,⟨(R (R u56 Z2902 56) u64 64),Z7145,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4247,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5301 u114 114),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2256,Z6739,Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z7394,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,Z7716,(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4558,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1844,(R Z5519 u96 96),Z1844,Z1844⟩,⟨(R u80 Z2500 80),Z6872,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 Z307 7),Z3712,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1132 7),(R (R Z4836 u76 76) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,(R Z5774 u114 114),Z1962,Z1962⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6996 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z464,Z3884,Z464,Z464⟩,⟨Z1379,Z5014,Z1379,Z1379⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6494 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2953 121),Z7168,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z696,(R Z4295 u90 90),Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R Z5342 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2276 107),Z6768,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3319,Z7517,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,(R Z7744 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z4675 u114 114),Z1023,Z1023⟩,⟨Z1860,(R (R Z5592 u96 96) u114 114),Z1860,Z1860⟩,⟨Z2585,Z6893,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z327 71),Z3756,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z4881 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7033,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4030 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1447,(R Z5203 u90 90),Z1447,Z1447⟩,⟨Z2180,Z6582,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7261,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4372 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,(R Z5374 u90 90),Z1736,Z1736⟩,⟨Z2336,Z6804,Z2336,Z2336⟩,⟨Z3359,Z7562,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z7613,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4443 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),(R Z5425 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2415 63),Z6835,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3633,Z7792,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z4773 u76 76),Z1092,Z1092⟩,⟨(R u117 Z1905 117),Z5661,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2655,Z6926,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z366 71),Z3828,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z4946 u90 90) u114 114),Z1235,Z1235⟩,⟨(R u56 Z2044 56),Z6118,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2879 56),Z7123,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z635,Z4200,Z635,Z635⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u107 Z2234 107),Z6720,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3116,Z7365,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4492 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1828,(R Z5482 u114 114),Z1828,Z1828⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6856,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3672,Z7824,Z290⟩,⟨Z1115,(R (R Z4800 u76 76) u96 96),Z1115,Z1115⟩,⟨(R Z1949 u46 46),Z5730,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2672 56),Z6973,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z4983 u96 96),Z1352,Z1352⟩,⟨(R Z2082 u120 120),Z6382,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2936 57),Z7149,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4263 u90 90) u96 96),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2260,Z6744,Z2260,Z2260⟩,⟨(R u126 Z3208 126),Z7496,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z7725,(R u65 Z63 65)⟩,⟨(R u20 Z971 20),Z4571,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1848,(R Z5536 u114 114),Z1848,Z1848⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6877,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3727,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z4843 u76 76) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R Z5826 u114 114),Z1968,Z1968⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7005,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z3982 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1388,(R Z5030 u114 114),Z1388,Z1388⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z7203,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4313,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2285,Z6774,Z2285,Z2285⟩,⟨Z3326,(R Z7523 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R Z7753 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),Z4703,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1864,(R Z5601 u96 96),Z1864,Z1864⟩,⟨Z2620,Z6897,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,(R (R Z4889 u76 76) u114 114),Z1177,Z1177⟩,⟨(R u7 Z1995 7),Z6006,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7044,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z550,(R Z4058 u90 90),Z550,Z550⟩,⟨(R (R Z1471 u30 30) u61 61),Z5225,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2187,Z6622,Z2187,Z2187⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7283,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 Z799 80),Z4382,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1743,(R Z5380 u90 90),Z1743,Z1743⟩,⟨(R Z2345 u125 125),Z6809,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,Z7581,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7625,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4450 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),(R Z5435 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2429,(R Z6840 u28 28),Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3642,Z7801,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4778 u76 76) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1919,(R Z5681 u114 114),Z1919,Z1919⟩,⟨Z2659,Z6931,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),Z3832,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z4958,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z6178,Z2052,Z2052⟩,⟨(R u56 Z2885 56),(R Z7130 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z649,Z4211,Z649,Z649⟩,⟨(R u63 Z1562 63),Z5272,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u107 Z2238 107),Z6725,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3120,Z7375,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7701,(R u65 Z34 65)⟩,⟨(R u20 Z921 20),Z4507,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1832,(R Z5494 u114 114),Z1832,Z1832⟩,⟨(R u80 Z2487 80),Z6860,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z294,Z3679,Z7833,Z294⟩,⟨Z1121,(R Z4816 u76 76),Z1121,Z1121⟩,⟨Z1953,(R Z5741 u114 114),Z1953,Z1953⟩,⟨(R u56 Z2677 56),Z6981,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z446,Z3876,Z446,Z446⟩,⟨(R Z1364 u28 28),Z4992,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2093 57),Z6406,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),Z7156,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z686,(R Z4271 u90 90),Z686,Z686⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5330 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2266 u43 43),Z6751,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u63 Z3231 63),(R Z7502 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7734 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z977 20),(R Z4627 u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1852,(R Z5560 u114 114),Z1852,Z1852⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6884,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3735,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z4853 u76 76) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z7017,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z3999 u76 76) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1392,(R Z5042 u114 114),Z1392,Z1392⟩,⟨(R Z2159 u46 46),Z6526,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2965,(R Z7217 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z725 7),Z4322,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨(R (R Z2316 u46 46) u61 61),Z6794,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3595,(R Z7761 u28 28),(R u20 Z158 20)⟩,⟨(R u117 Z1056 117),(R (R Z4738 u76 76) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1868,(R (R Z5611 u96 96) u114 114),Z1868,Z1868⟩,⟨Z2635,Z6903,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z3775,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1191 56),Z4927,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2010 71),Z6022,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z7082,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4071 u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1485,(R Z5239 u96 96),Z1485,Z1485⟩,⟨(R u107 Z2219 107),Z6646,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3048 121),(R Z7310 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z4400 u114 114),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨Z1756,(R Z5395 u90 90),Z1756,Z1756⟩,⟨(R u126 Z2382 126),Z6814,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z7588 u28 28),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4422 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),(R (R Z5406 u90 90) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2391 126),Z6824,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3615,(R Z7768 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,(R (R Z4745 u76 76) u114 114),Z1070,Z1070⟩,⟨(R Z1894 u53 53),(R Z5630 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2645,Z6911,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z344 7),Z3784,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4938 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2019 71),Z6050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z7102,Z2825,Z2825⟩⟩,⟨⟨Z621,Z4095,Z621,Z621⟩,⟨(R Z1497 u125 125),Z5247,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2224 107),Z6694,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3092 u64 64),Z7338,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3441,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z877 20),Z4471,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨(R u107 Z2440 107),(R Z6846 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z269,Z3651,Z7809,Z269⟩,⟨Z1105,(R (R Z4787 u76 76) u90 90),Z1105,Z1105⟩,⟨Z1934,(R Z5696 u114 114),Z1934,Z1934⟩,⟨Z2664,Z6957,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z4971,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,Z6269,Z2069,Z2069⟩,⟨(R u56 Z2897 56),(R Z7136 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4231 u114 114),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1591,(R Z5292 u114 114),Z1591,Z1591⟩,⟨Z2253,Z6735,Z2253,Z2253⟩,⟨(R u126 Z3201 126),Z7390,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7713,(R u1 Z40 1)⟩,⟨Z958,(R Z4531 u114 114),Z958,Z958⟩,⟨Z1837,(R Z5513 u96 96),Z1837,Z1837⟩,⟨(R u80 Z2495 80),Z6867,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u7 Z303 7),Z3707,Z7845,(R u7 Z303 7)⟩,⟨Z1127,(R (R Z4830 u76 76) u96 96),Z1127,Z1127⟩,⟨Z1959,(R Z5768 u114 114),Z1959,Z1959⟩,⟨(R u20 Z2682 20),(R Z6993 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1373,(R Z5006 u114 114),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6442,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z7165,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4288 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1675 1),(R Z5338 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2271 107),Z6757,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3302 126),Z7514,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z87,Z3566,(R Z7741 u28 28),Z87⟩,⟨(R u20 Z989 20),Z4655,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1857,Z5579,Z1857,Z1857⟩,⟨Z2581,Z6890,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z324 71),Z3750,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z4866 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2764 117),Z7027,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4022 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5200 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2171,(R Z6554 u28 28),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7253 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4350,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5366 u90 90),Z1729,Z1729⟩,⟨Z2330,Z6800,Z2330,Z2330⟩,⟨Z3352,Z7557,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z7603,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4437 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R u63 Z2404 63),Z6832,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3619,Z7783,(R (R Z193 u76 76) u84 84)⟩,⟨Z1082,(R Z4770 u76 76),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R (R Z5641 u96 96) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,(R Z6922 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z363 71),Z3823,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4942 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u117 Z2863 117),Z7114,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z629,(R Z4191 u90 90),Z629,Z629⟩,⟨(R u126 Z1536 126),Z5258,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2230 107),Z6717,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3106,(R Z7356 u28 28),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3447,(R Z7689 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4482,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R Z5467 u114 114),Z1825,Z1825⟩,⟨(R (R Z2475 u46 46) u64 64),Z6852,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3665,Z7814,Z287⟩,⟨Z1112,(R (R Z4794 u76 76) u90 90),Z1112,Z1112⟩,⟨(R Z1945 u46 46),Z5715,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2668,Z6969,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z3863,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R Z4979 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2079 u120 120),(R Z6362 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7146,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4248,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5313 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2257,Z6740,Z2257,Z2257⟩,⟨(R u126 Z3205 126),Z7490,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7717,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z4559,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,Z5521,Z1845,Z1845⟩,⟨Z2501,Z6874,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z308 7),Z3713,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z4838 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,(R Z5777 u114 114),Z1963,Z1963⟩,⟨(R u20 Z2686 20),(R Z6997 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,⟨Z1381,(R Z5015 u114 114),Z1381,Z1381⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6498,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2955 121),Z7169,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z703,(R Z4306 u90 90),Z703,Z703⟩,⟨(R u65 Z1695 65),(R (R Z5344 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2279,Z6771,Z2279,Z2279⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z4687 u114 114),Z1044,Z1044⟩,⟨Z1861,(R Z5596 u96 96),Z1861,Z1861⟩,⟨Z2586,Z6894,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z328 71),Z3757,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z4883 u76 76) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5994,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7039,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4031 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1461,(R Z5206 u90 90),Z1461,Z1461⟩,⟨Z2183,Z6602,Z2183,Z2183⟩,⟨(R u57 Z3020 57),Z7266,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4374,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,(R Z5375 u90 90),Z1738,Z1738⟩,⟨Z2339,Z6805,Z2339,Z2339⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z7614,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4446 u96 96) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z5426,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u63 Z2417 63),Z6837,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3635,Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z4774 u76 76),Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z5665,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2656,Z6927,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),Z3829,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z4947 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2046 56),Z6126,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2881 56),Z7124,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z641,(R Z4203 u96 96),Z641,Z641⟩,⟨Z1554,Z5269,Z1554,Z1554⟩,⟨(R u107 Z2235 107),(R Z6721 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3117,Z7366,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7695 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4494,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1829,Z5486,Z1829,Z1829⟩,⟨Z2482,Z6857,Z2482,Z2482⟩⟩,⟨⟨Z291,Z3674,Z7825,Z291⟩,⟨Z1116,(R Z4805 u76 76),Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R Z5732 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6976,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R (R Z4985 u96 96) u114 114),Z1358,Z1358⟩,⟨Z2083,Z6386,Z2083,Z2083⟩,⟨(R u57 Z2937 57),Z7153,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4264 u90 90) u96 96),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5321 u90 90) u114 114),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2261,Z6745,Z2261,Z2261⟩,⟨(R u126 Z3209 126),Z7497,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,Z7727,(R u65 Z64 65)⟩,⟨(R u20 Z973 20),Z4582,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1849,Z5543,Z1849,Z1849⟩,⟨(R u121 Z2547 121),Z6878,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3729,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z4847 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5838 u114 114),Z1969,Z1969⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7010,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z3983 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1389,Z5031,Z1389,Z1389⟩,⟨Z2140,Z6514,Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5350 u90 90) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2294 u76 76),Z6775,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3327,(R Z7526 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R Z7754 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z4734 u76 76),Z1051,Z1051⟩,⟨Z1865,(R (R Z5602 u96 96) u114 114),Z1865,Z1865⟩,⟨Z2623,Z6898,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R (R Z4892 u76 76) u114 114),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6010,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7049,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z555,(R Z4059 u90 90),Z555,Z555⟩,⟨(R (R Z1472 u30 30) u61 61),Z5227,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2188,Z6626,Z2188,Z2188⟩,⟨(R u57 Z3033 57),Z7284,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),Z4383,(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1749,(R Z5390 u90 90),Z1749,Z1749⟩,⟨(R Z2346 u125 125),Z6810,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7583,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7628,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4451 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R (R Z5437 u96 96) u114 114),Z1814,Z1814⟩,⟨Z2431,(R Z6841 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3644,Z7803,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4782 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨Z2660,Z6946,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z4960 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6190,Z2057,Z2057⟩,⟨(R u56 Z2888 56),(R Z7131 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z650,Z4215,Z650,Z650⟩,⟨(R u63 Z1563 63),Z5275,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 Z2239 107),Z6726,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3121,Z7379,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7703,(R u1 Z36 1)⟩,⟨(R u20 Z926 20),Z4508,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1833,(R Z5497 u114 114),Z1833,Z1833⟩,⟨Z2488,Z6861,Z2488,Z2488⟩⟩,⟨⟨Z295,Z3689,Z7835,Z295⟩,⟨Z1123,(R (R Z4820 u76 76) u114 114),Z1123,Z1123⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u56 Z2678 56),(R Z6982 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z450,Z3877,Z450,Z450⟩,⟨Z1368,(R Z4996 u114 114),Z1368,Z1368⟩,⟨(R u57 Z2100 57),(R Z6410 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z687,(R Z4275 u90 90),Z687,Z687⟩,⟨(R u1 Z1663 1),(R Z5332 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2267 u43 43),Z6753,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7503,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R Z7736 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z980 20),(R Z4628 u114 114),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1853,Z5564,Z1853,Z1853⟩,⟨Z2567,Z6885,Z2567,Z2567⟩⟩,⟨⟨(R u71 Z319 71),Z3737,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z4860 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨(R u117 Z2755 117),Z7023,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z493,(R Z4002 u76 76),Z493,Z493⟩,⟨Z1393,(R Z5045 u114 114),Z1393,Z1393⟩,⟨(R Z2161 u46 46),Z6530,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7227,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4330,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1717,(R (R Z5357 u90 90) u114 114),Z1717,Z1717⟩,⟨(R (R Z2318 u46 46) u61 61),Z6795,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z7535,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z159,Z3596,(R Z7762 u28 28),Z159⟩,⟨(R u117 Z1058 117),(R Z4739 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1869,(R Z5615 u96 96),Z1869,Z1869⟩,⟨Z2640,Z6905,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3776,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1193 20),Z4929,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2012 71),Z6026,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),Z7084,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,⟨Z1487,(R Z5240 u96 96),Z1487,Z1487⟩,⟨(R u107 Z2220 107),Z6650,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7314,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),Z4403,(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨(R Z1759 u114 114),(R (R Z5397 u90 90) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u126 Z2384 126),Z6815,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7589 u28 28),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4423 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u114 114),(R Z5410 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u126 Z2393 126),(R Z6829 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3616,Z7771,(R Z189 u76 76)⟩,⟨Z1076,(R Z4746 u76 76),Z1076,Z1076⟩,⟨(R Z1895 u53 53),(R (R Z5632 u96 96) u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2646,Z6912,Z2646,Z2646⟩⟩,⟨⟨(R Z360 u16 16),Z3786,(R Z360 u16 16),(R Z360 u16 16)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z4939 u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u71 Z2021 71),Z6053,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7103,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z624,(R Z4099 u114 114),Z624,Z624⟩,⟨(R Z1498 u125 125),Z5248,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2225 107),Z6698,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7347,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,Z7656,(R u65 Z24 65)⟩,⟨(R u20 Z878 20),Z4472,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1822,(R Z5458 u114 114),Z1822,Z1822⟩,⟨(R Z2451 u127 127),(R Z6847 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z270,Z3654,Z7810,Z270⟩,⟨Z1107,(R (R Z4789 u76 76) u90 90),Z1107,Z1107⟩,⟨Z1936,Z5700,Z1936,Z1936⟩,⟨Z2665,Z6960,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z4973 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,Z6273,Z2071,Z2071⟩,⟨(R (R u56 Z2899 56) u64 64),Z7140,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4232 u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u96 96),Z5296,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2254,Z6737,Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z7391,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,Z7714,(R u1 Z41 1)⟩,⟨Z961,Z4535,Z961,Z961⟩,⟨Z1838,(R (R Z5515 u96 96) u114 114),Z1838,Z1838⟩,⟨(R u80 Z2498 80),Z6868,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u7 Z304 7),Z3708,Z7846,(R u7 Z304 7)⟩,⟨Z1128,(R (R Z4831 u76 76) u96 96),Z1128,Z1128⟩,⟨Z1960,Z5769,Z1960,Z1960⟩,⟨(R u56 Z2683 56),(R Z6994 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z461,Z3882,Z461,Z461⟩,⟨Z1375,Z5010,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6450,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),Z7166,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4291 u90 90) u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1689 65),(R (R Z5340 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2273 107),Z6759,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7515,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3568,(R Z7742 u28 28),Z88⟩,⟨(R (R u20 Z992 20) u28 28),Z4666,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1858,(R Z5588 u96 96),Z1858,Z1858⟩,⟨Z2582,(R Z6891 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z325 71),Z3752,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4876 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5982,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7031,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4026 u76 76) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5201 u90 90),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2175,(R Z6562 u28 28),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7255 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4363,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R (R Z5367 u90 90) u114 114),Z1734,Z1734⟩,⟨Z2332,Z6801,Z2332,Z2332⟩,⟨Z3353,Z7559,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z7607,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4439 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z5421,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 Z2409 63),Z6833,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z194,Z3620,Z7787,Z194⟩,⟨Z1088,(R (R Z4771 u76 76) u96 96),Z1088,Z1088⟩,⟨Z1902,Z5653,Z1902,Z1902⟩,⟨Z2651,Z6923,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z3826,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z4944 u90 90),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2041,Z6098,Z2041,Z2041⟩,⟨(R u117 Z2864 117),(R Z7118 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z631,Z4195,Z631,Z631⟩,⟨(R u126 Z1546 126),Z5261,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2232 107),Z6718,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3114,(R Z7357 u28 28),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4490 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1826,Z5471,Z1826,Z1826⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6854,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3670,Z7815,Z288⟩,⟨Z1113,(R (R Z4797 u76 76) u90 90),Z1113,Z1113⟩,⟨(R Z1946 u46 46),Z5725,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u20 Z2670 20),Z6971,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4980 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),Z6370,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7147,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4254 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5317 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2258,Z6741,Z2258,Z2258⟩,⟨(R u126 Z3206 126),(R Z7491 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z7719,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z4563,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R Z5526 u114 114),Z1846,Z1846⟩,⟨Z2507,Z6875,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3715,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z4839 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,(R Z5817 u114 114),Z1965,Z1965⟩,⟨Z2700,(R Z7000 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,⟨Z1384,Z5016,Z1384,Z1384⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),Z7184,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z705,(R Z4307 u90 90),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5345 u90 90) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2280,Z6772,Z2280,Z2280⟩,⟨Z3322,Z7519,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R Z7750 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4688 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1862,(R Z5598 u96 96),Z1862,Z1862⟩,⟨Z2613,Z6895,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z3758,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z4884 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7040,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4042 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5214,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2185,Z6610,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z7267,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4375,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R (R Z5376 u90 90) u114 114),Z1739,Z1739⟩,⟨(R Z2342 u125 125),Z6807,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z7615,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4447 u96 96) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),Z5429,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2423 u43 43),Z6838,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3637,Z7799,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4776 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1911 117),(R Z5666 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2657,Z6928,Z2657,Z2657⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3830,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1242 57),(R Z4950 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),(R Z6130 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2882 56),Z7127,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z646,(R Z4204 u96 96),Z646,Z646⟩,⟨(R u63 Z1557 63),Z5270,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2236 107),Z6723,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3118,Z7369,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4495,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1830,(R Z5488 u114 114),Z1830,Z1830⟩,⟨(R u80 Z2484 80),Z6858,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z292,Z3675,Z7827,Z292⟩,⟨Z1118,(R (R Z4807 u76 76) u114 114),Z1118,Z1118⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u20 Z2675 20),Z6978,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z436,Z3874,Z436,Z436⟩,⟨Z1359,(R Z4986 u96 96),Z1359,Z1359⟩,⟨(R u57 Z2089 57),Z6394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z7154,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,(R Z4266 u90 90),Z683,Z683⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5325 u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2262,Z6746,Z2262,Z2262⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7499,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,Z7728,(R u65 Z65 65)⟩,⟨(R u20 Z974 20),Z4583,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1850,(R Z5545 u114 114),Z1850,Z1850⟩,⟨(R u121 Z2548 121),Z6879,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3732,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z4849 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1971,(R Z5841 u114 114),Z1971,Z1971⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7012,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z3990 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1390,Z5034,Z1390,Z1390⟩,⟨Z2151,Z6517,Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z7210,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4315,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5352 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,Z6777,Z2295,Z2295⟩,⟨Z3328,(R Z7527 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R Z7757 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4735 u76 76) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1866,(R Z5606 u96 96),Z1866,Z1866⟩,⟨Z2632,Z6899,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),Z3763,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1183 20),(R Z4896 u76 76),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1997 7),Z6014,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7058 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z561,Z4063,Z561,Z561⟩,⟨Z1476,(R Z5229 u114 114),Z1476,Z1476⟩,⟨(R u107 Z2216 107),Z6634,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3046 121),Z7289,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4391,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1751,(R (R Z5391 u90 90) u114 114),Z1751,Z1751⟩,⟨(R u126 Z2377 126),Z6811,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7633 u28 28),(R u65 Z20 65)⟩,⟨Z864,(R Z4462 u96 96),Z864,Z864⟩,⟨Z1818,(R Z5438 u96 96),Z1818,Z1818⟩,⟨(R u107 Z2432 107),(R Z6843 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3645,Z7804,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4784 u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1925,(R Z5687 u114 114),Z1925,Z1925⟩,⟨Z2661,Z6947,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z4964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6194 u28 28),Z2058,Z2058⟩,⟨(R u56 Z2890 56),(R Z7132 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z651,Z4223,Z651,Z651⟩,⟨(R u63 Z1566 63),Z5285,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2240 107),Z6729,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3123,Z7383,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7705,(R u1 Z37 1)⟩,⟨Z943,Z4515,Z943,Z943⟩,⟨Z1834,(R Z5509 u96 96),Z1834,Z1834⟩,⟨(R u80 Z2489 80),Z6862,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z296,Z3690,Z7839,Z296⟩,⟨Z1124,(R Z4821 u76 76),Z1124,Z1124⟩,⟨Z1955,(R Z5762 u114 114),Z1955,Z1955⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6986,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z452,Z3878,Z452,Z452⟩,⟨Z1369,Z5000,Z1369,Z1369⟩,⟨(R u57 Z2102 57),Z6418,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z7159,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4283 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R Z5333 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2268,(R Z6754 u28 28),Z2268,Z2268⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7508,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R Z7737 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z982 20),Z4631,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1854,(R Z5566 u114 114),Z1854,Z1854⟩,⟨Z2573,Z6887,Z2573,Z2573⟩⟩,⟨⟨(R u71 Z320 71),Z3738,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z4861 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5962,Z1975,Z1975⟩,⟨(R u117 Z2757 117),Z7024,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z514,(R Z4010 u76 76),Z514,Z514⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5194 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2162 u46 46),(R Z6538 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7243,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4339,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1723,(R Z5358 u90 90),Z1723,Z1723⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3611,(R Z7764 u28 28),(R u20 Z160 20)⟩,⟨(R u117 Z1062 117),(R Z4741 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1870,(R Z5625 u96 96),Z1870,Z1870⟩,⟨Z2642,Z6906,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z3778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4931 u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2013 71),Z6029,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7090,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,⟨Z1490,(R (R Z5241 u96 96) u114 114),Z1490,Z1490⟩,⟨(R u107 Z2221 107),Z6674,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3059 121),(R Z7322 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),Z4414,(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1760,(R Z5398 u90 90),Z1760,Z1760⟩,⟨(R u126 Z2386 126),Z6816,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z7590 u28 28),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38003 ok38003)
