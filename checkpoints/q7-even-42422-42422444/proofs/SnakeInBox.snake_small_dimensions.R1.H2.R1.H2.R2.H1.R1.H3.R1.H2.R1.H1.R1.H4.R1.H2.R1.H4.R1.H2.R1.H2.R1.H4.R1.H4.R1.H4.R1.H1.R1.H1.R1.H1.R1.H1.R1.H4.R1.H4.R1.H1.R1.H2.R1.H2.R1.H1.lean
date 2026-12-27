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
private def s41827 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 909835988728627270) (lf 90117)) (node (lf 18143888236565) (lf 8486340027006813945880) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192414) (lf 8634112156672061128762) (lf 105015844192414) (lf 105015844192414)) (node (lf 15571132642) (lf 7674539170375017906196) (lf 15571132642) (lf 15571132642))) (node (node (lf 7379382255801213173892) (lf 116557292929035) (lf 1071978771601277022) (lf 7379382255801213173892)) (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906121) (lf 128650914381910) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927727) (lf 127555698081814) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 1053942377691824182) (lf 3288604689) (lf 3288604689)) (node (lf 129205167022243) (lf 1053954470104891432) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 7305649318299359805448) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 7305703374689027883040) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1026940571136852058) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959840803) (lf 1035922480349102124) (lf 3959840803) (lf 3959840803)) (node (lf 1558297154224275482) (lf 6051198665889813790732) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 118759605190694) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3539301) (lf 130856380727406) (lf 1204359)) (node (lf 87971467526284) (lf 8412670144302153367576) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161600707) (lf 981894677983346760) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7305658332095684329492) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565667) (lf 8043735265026314502172) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 7674476113383164837896) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908913) (lf 6272613645666841002010) (lf 1908913) (lf 1908913))) (node (node (lf 1812111379) (lf 102262634921995) (lf 1812111379) (lf 1812111379)) (node (lf 11068262641749675245580) (lf 126451891093544) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027432137) (lf 8781397851398063046664) (lf 14027432137) (lf 14027432137)) (node (lf 3260685) (lf 7453376406470775062560) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527668744) (lf 126453166309478) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1396180759362289702) (lf 8633995060882726027318) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 778331) (lf 7674521151578461880332) (lf 778331) (lf 778331)) (node (lf 3359035) (lf 1044957170481479718) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 15571026110) (lf 2483134469)) (node (lf 14966579351) (lf 900805692213231644) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 8486484170782192386124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 127553281490964) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 85769960259595) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88859811084653856798556166) (lf 8634112140179386712092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162635) (lf 8781316786604770230280) (lf 59928820162635) (lf 59928820162635)) (node (lf 1728691) (lf 7305703371390492999706) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 112155958018059) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 8412553061706957799468) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 999900281473581064) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007061) (lf 8633778871607937433624) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322647) (lf 1026920778652483638) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520355377184) (lf 8191093036038052151308) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227973) (lf 101166881472560) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3416479) (lf 972891882009526342) (lf 581639)) (node (lf 88521290514584) (lf 774704905868115996) (lf 88521290514584) (lf 88521290514584)) (node (lf 1035941177416278150) (lf 981901275053113428) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857656139978) (lf 7453178242589612261398) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695883) (lf 918828891312324652) (lf 1695883) (lf 1695883)) (node (lf 1333091880732491784) (lf 981886979388424232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114362968260748) (lf 972862191034384392) (lf 114362968260748) (lf 114362968260748)) (node (lf 25233924214) (lf 6493992592248802672672) (lf 25233924214) (lf 25233924214))) (node (node (lf 7822122132367603810436) (lf 1053958868151468043) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 8043735273822407524396) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 972886380290555912) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 972891879727824932) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 7527046284777389129752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627285393434) (lf 8043735281518988918842) (lf 172627285393434) (lf 172627285393434)) (node (lf 15772475619) (lf 999900281742016524) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 127557845778480) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 127556637884486) (lf 155659)) (node (lf 1279039888305635348) (lf 7822320290746845429784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 2621488) (lf 918844280918343752) (lf 2621488) (lf 2621488)) (node (lf 1892455) (lf 6272613642368306118676) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 702645113813434392) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 7527172387765978988572) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874296258696) (lf 1053962167626055770) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 936831191234412566) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 918836583665713159) (lf 10805715085) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 1035944469373550632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 8191093033839028895752) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 891813892027105312) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 119854821228551) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 828743704692031500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 118760007843878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3457383) (lf 108864402407492) (lf 1335435)) (node (lf 6375612447) (lf 981868287690981400) (lf 6375612447) (lf 6375612447)) (node (lf 1017928978064261315) (lf 954875276960628812) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 127008828350631) (lf 7305703368091958116372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95117487743109) (lf 918820090991050759) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026915284114751620) (lf 954848890963263516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314784459) (lf 5534689829625983565832) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 954873081225707592) (lf 3422740499) (lf 3422740499)) (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 855780695350837256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 1044943975939096608) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507029) (lf 128652189565034) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 778271) (lf 693631312992616460) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 101166478819370) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 118760543928388) (lf 4630814725)) (node (lf 270367) (lf 1053928081825529884) (lf 270367) (lf 270367)) (node (lf 56630151028807) (lf 8634103159368411021388) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084331) (lf 8191246162823429537812) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647179) (lf 112155286634507) (lf 647179) (lf 647179)) (node (lf 127005875298467) (lf 900814488306286632) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 675614715459846152) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147495) (lf 118759605092378) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704458261) (lf 1035940071326973963) (lf 5704458261) (lf 5704458261)) (node (lf 11879702695) (lf 7822320301741961707564) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 891817188951375880) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 1044931881579446308) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007049) (lf 837753097467265048) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 900822185827434554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 972870987395973132) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 999900284157935664) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3539325) (lf 127557845958726) (lf 1630343)) (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8634112170965712289876) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 7674566193072293806102) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 1433759) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 918844280247222312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 6493974564656153624584) (lf 5436465227) (lf 5436465227)) (node (lf 7986864223) (lf 8191093047033168429088) (lf 7986864223) (lf 7986864223))) (node (node (lf 954848893111279748) (lf 125351037157383) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288670225) (lf 954857687056285740) (lf 3288670225) (lf 3288670225)) (node (lf 12618104419007622332438) (lf 1044946173351772168) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260711) (lf 1071975469576732708) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 8486276976612030644248) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 954865383637680186) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 7674737324360576057356) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 111063426596938) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 999910180299456586) (lf 548883)) (node (lf 88521223397525) (lf 7822338305145354944536) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 8634031099575349706824) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 720657308803399700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 918817896196046872) (lf 614411) (lf 614411)) (node (lf 3020202019) (lf 8633977032190565351452) (lf 3020202019) (lf 3020202019)) (node (lf 58829174300739) (lf 1053968764695822438) (lf 58829174300739) (lf 58829174300739)) (node (lf 1076488969238724782) (lf 8191246163922941165590) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 102263641784378) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 126450683002920) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 855775197792616456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529))) (node (node (lf 819742003801809030) (lf 1035953265466703883) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3422855189) (lf 900819986804178998) (lf 3422855189) (lf 3422855189)) (node (lf 122060489244874) (lf 7453151215494289850380) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424565) (lf 118758396428326) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3457387) (lf 936857586895552582) (lf 1597603)) (node (lf 10805829787) (lf 8634058094784834912280) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 8634031101774372962380) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 891813891221798932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 85770967367708) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368103) (lf 1053928081825906716) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 6493920521460625080328) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 6272640667264605274138) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 981894678989979720) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470564) (lf 8412535047308448284716) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933443) (lf 7674638242969750470664) (lf 5704933443) (lf 5704933443)) (node (lf 3326223) (lf 127557845647392) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 6862891440528599253016) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 1026920777310191670) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610177917086) (lf 972862191302819852) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 7453376411968333201450) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 999913472794427460) (lf 10000375941)) (node (lf 270365) (lf 7379472334386467536924) (lf 270365) (lf 270365)) (node (lf 98531217785703672605851654) (lf 1053954471044661324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475786) (lf 972891878654083092) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81605370723245044590002182) (lf 128652189450280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1035927981061849222) (lf 1026915279751708712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386436) (lf 8191029983444245594120) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974935) (lf 8191246166121964421146) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 112158239719435) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 900814491527741484) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 999903580008464392) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 118759605174308) (lf 3277083) (lf 3277083))) (node (node (lf 7969822186296669536392) (lf 981868287690604568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416630936) (lf 7822338323837052616762) (lf 12416630936) (lf 12416630936)) (node (lf 7181492323) (lf 972874285930905612) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 936845484885573680) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 1071984267951456326) (lf 40134926082057)) (node (lf 6644080675) (lf 8486322014807327686684) (lf 6644080675) (lf 6644080675)) (node (lf 128107132035271) (lf 1035947767908483158) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 8191093041535610290198) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 94566053412875) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 1026930672914726952) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 7305631303900850290696) (lf 5302214727) (lf 5302214727)) (node (lf 25636487262) (lf 855775199403229216) (lf 25636487262) (lf 25636487262))) (node (node (lf 47830836387863) (lf 128651921014870) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318457409680) (lf 1053936877918928940) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311240331416) (lf 999917873659625480) (lf 119311240331416) (lf 119311240331416)) (node (lf 3457321) (lf 7305703377987562766374) (lf 3457321) (lf 3457321))) (node (node (lf 120409073901723) (lf 8412535036313332006936) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454618) (lf 1053944574500323386) (lf 104466155454618) (lf 104466155454618)) (node (lf 59930162520101) (lf 1044957168736649228) (lf 59930162520101) (lf 59930162520101)) (node (lf 3539285) (lf 15570813112) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 127557308973136) (lf 1138821)) (node (lf 720662262378037388) (lf 8486421091800106762264) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 1035937872303800392) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 8191075026037589147668) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1663115) (lf 1035911484024225803) (lf 1663115) (lf 1663115)) (node (lf 2751766533) (lf 8412634117704157593628) (lf 2751766533) (lf 2751766533)) (node (lf 99740291179273090748661770) (lf 828739306377019400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958097) (lf 999917874599149590) (lf 1958097) (lf 1958097))) (node (node (lf 14027202705) (lf 1035930175722176523) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 1053962166686400552) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 7674593206973476683784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326217) (lf 118760007794720) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 125352379449355) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669825044) (lf 918834385313693750) (lf 20669825044) (lf 20669825044)) (node (lf 999919527894007962) (lf 1044916486805815308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359031) (lf 972891879862042662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 118760813346890) (lf 1409359877)) (node (lf 10671579287) (lf 1035911485232824344) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1035940071327055948) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 127555698065428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 1035913683047514123) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 981870488727535644) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 7674512142180183867400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 8191102050933888303130) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 109959216431111) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 101164197117960) (lf 14698586323) (lf 14698586323)) (node (lf 3277077) (lf 7305658340891777351716) (lf 3277077) (lf 3277077))) (node (node (lf 101715631349909) (lf 702645110525100056) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 8412697182392592056374) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 7305631306099873546252) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 999917875941326890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3187075) (lf 15571025988) (lf 1105927)) (node (lf 88521357631641) (lf 8043555121041219354652) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486189767) (lf 1053958868151484500) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164155175485482) (lf 8781650059574266019860) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433745) (lf 819749693805658123) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 900822184887795752) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 6272586614173472079880) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986667575) (lf 127557845598234) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525703317) (lf 1026937272333533268) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 14295908500) (lf 118756383162376) (lf 14295908500) (lf 14295908500)) (node (lf 3391773) (lf 118760007827492) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 83570937102360) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416630936) (lf 8486421110491804434490) (lf 12416630936) (lf 12416630936)) (node (lf 15504023779) (lf 891813890684928012) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 972886382974910512) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869319544422404) (lf 83571943604235) (lf 127557846040656) (lf 79791760605869319544422404)) (node (lf 3422904355) (lf 7527109337371195686940) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147913) (lf 1053967664244621398) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076833871) (lf 101165136642070) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 918834384642424839) (lf 5435957261) (lf 5435957261)) (node (lf 129205167038635) (lf 954875276826345512) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 8191075019440519381000) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 828755800662294560) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 9060679766) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417827) (lf 8634058105779951190060) (lf 417827) (lf 417827)) (node (lf 52232909905995) (lf 1071984263790706696) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 101166210383910) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539944263818) (lf 7527109335172172431384) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 8634058113476532584506) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603336999258325028) (lf 1044917586854330388) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 14497022020) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 936857586492899398) (lf 155653)) (node (lf 18143888236557) (lf 8633913979596758794264) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 1035930176930496570) (lf 105015844126878) (lf 105015844126878)) (node (lf 127558718603428) (lf 972862191839690772) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 900799099506311300) (lf 9060401163) (lf 130857454731374) (lf 900799099506311300)) (node (lf 11476983971) (lf 8486340029205837201436) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045382) (lf 8634103167064992415834) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503516619794991923246) (lf 118760007712790) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 100063611633675) (lf 5436088337) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 112158239719464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 7453223270889304653832) (lf 16040730831) (lf 16040730831)) (node (lf 3326211) (lf 1044931881311010848) (lf 3326211) (lf 3326211))) (node (node (lf 87421443301523) (lf 1035947767908483083) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 1053936878858616876) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224209946) (lf 6124985642184786214924) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 999900283486847014) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3359079) (lf 127558248497246) (lf 1335431)) (node (lf 1302559) (lf 8486457120597125791768) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1026930674257133640) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 8191102047635353419796) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000833945388945089052676) (lf 819740903416971292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 8412670146501176623132) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 972854494452875272) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638077617) (lf 828750302701420570) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422724115) (lf 102263910498362) (lf 3422724115) (lf 3422724115)) (node (lf 11068532859376786292772) (lf 128650914381864) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724066449) (lf 7453250292487068925960) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 7674737335355692335136) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 128650914381831) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396180759362289686) (lf 918834387595395126) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 778327) (lf 6125012663782550487052) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 7305703380186586021930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 130856380776558) (lf 4630618117)) (node (lf 14966841503) (lf 918820090991149084) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943859833552900) (lf 8634058123372137234508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 7453376399873705295892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253969) (lf 102258474024971) (lf 253969) (lf 253969)) (node (lf 88859811120685952419553286) (lf 1035913684256079900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 5903633718300100444168) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 7453277323980437848090) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1946329107) (lf 981896874993221643) (lf 1946329107) (lf 1946329107)) (node (lf 7449468971) (lf 8633913990591875072044) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 127555697967112) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293463) (lf 7305703376888051138596) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349897) (lf 702645112806801432) (lf 101715631349897) (lf 101715631349897)) (node (lf 135801968320663) (lf 1035927977907241014) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520355377184) (lf 828753600296828940) (lf 193520355377184) (lf 193520355377184)) (node (lf 3342661) (lf 891813893100847152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 3441021) (lf 8191291226307494019142) (lf 1122439)) (node (lf 88521290514576) (lf 6863008536317934354460) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 8486529211176512684116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857656139946) (lf 8781343815899115896854) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 1026922976333217832) (lf 1400875) (lf 1400875)) (node (lf 13758972044) (lf 8781343808202534502408) (lf 13758972044) (lf 13758972044)) (node (lf 25233924214) (lf 828752502127362080) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848893111279762) (lf 116557293224020) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288703017) (lf 8412670155297269645356) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 8191246156226359771144) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 8191291207615796346916) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 7822194189957278826520) (lf 102815008792731) (lf 102815008792731)) (node (lf 172627285327898) (lf 8412670162993851039802) (lf 172627285327898) (lf 172627285327898)) (node (lf 15504007363) (lf 127555697999884) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 1071975470382039088) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 1071965575314260038) (lf 286731)) (node (lf 1279039888305635340) (lf 8043681219631762702360) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 2621472) (lf 8412634141893413404744) (lf 2621472) (lf 2621472)) (node (lf 61029808365607) (lf 6493974571253223391252) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 106507) (lf 83571943735320) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 900805693153017884) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766045320) (lf 8634112179761805312100) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911023) (lf 118757322686486) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 918836583665713163) (lf 11879456909) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 1053958868151468072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 1044925282630533128) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 909828290536620064) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 119855828107354) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 855765302456254476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 999903582021730342) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3359083) (lf 114361960628292) (lf 1597579)) (node (lf 2080595991) (lf 1026904284635775000) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 8043735291414593568844) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 1044931880505704468) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112709673787525) (lf 918820090991050763) (lf 112709673787525) (lf 112709673787525)) (node (lf 125355399856260) (lf 981870486714236956) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439491) (lf 5682263782215928414216) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 109956934729735) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 7822239236948668891180) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 792708305771692040) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 972891879459389472) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929289) (lf 702645107438092312) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 8634031089679745056822) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087639) (lf 7305604284502109274124) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 118759605223466) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 999907975236206660) (lf 9463472261)) (node (lf 2214830105) (lf 85769960357916) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 1026932873280389196) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930565173323) (lf 1044943975133790228) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 385055) (lf 116553870016523) (lf 385055) (lf 385055)) (node (lf 127005875364007) (lf 918828887084204072) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 127555698114586) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704491029) (lf 1053954470104891403) (lf 5704491029) (lf 5704491029)) (node (lf 12819243183) (lf 900814489246040108) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 909831587460890632) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162395) (lf 104465954013220) (lf 3162395) (lf 3162395))) (node (node (lf 6789122479188201341064) (lf 918817891967893528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 8043681238323460374586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 8191120057635816423436) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 127555698294832) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1071975471858434118) (lf 1122313)) (node (lf 2617548835) (lf 819740899860201500) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1035944470581657684) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742797) (lf 972865490508840982) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695903) (lf 1026915282369413164) (lf 1695903) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 828750301493461000) (lf 5436465223) (lf 5436465223)) (node (lf 210014640652382) (lf 1044925284241145888) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 126450683002891) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 981879282807259180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307448473) (lf 972891877848776712) (lf 119311307448473) (lf 119311307448473)) (node (lf 3309863) (lf 1044957170347261988) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 774702706844860440) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 981886979388653626) (lf 105015911211163) (lf 105015911211163)) (node (lf 8634112179769926238370) (lf 1044943974596919308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 114361961480272) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 127556906319946) (lf 548899)) (node (lf 88521223397517) (lf 918817892639277080) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 954873080219074632) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 7305631310497920057364) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155211) (lf 954846692946640920) (lf 1155211) (lf 1155211)) (node (lf 6778298403) (lf 900805695434719260) (lf 6778298403) (lf 6778298403)) (node (lf 58829979639883) (lf 5460866824533992112136) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958121) (lf 1044943975268007958) (lf 1958121) (lf 1958121))) (node (node (lf 14026940553) (lf 102260353220619) (lf 14026940553) (lf 14026940553)) (node (lf 59926672416811) (lf 128649974693928) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 747672309497905160) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 127555698163744) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 1053967666190827620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 20669939748) (lf 8633977046484216512566) (lf 20669939748) (lf 20669939748)) (node (lf 122060489244826) (lf 7674512144379207122956) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473717) (lf 127554489450534) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 118760544911430) (lf 7158066364012550996100)) (node (lf 10805829783) (lf 981868289704280088) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 954875279242330188) (lf 46734412161093) (lf 46734412161093)) (node (lf 8781695141208057757862) (lf 936849887495585812) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239321546787) (lf 85769960734748) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 828743704423596040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1035937874518523976) (lf 14161191059) (lf 14161191059)) (node (lf 96768634470540) (lf 8486322023603420708908) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 972874285662470152) (lf 5704933395) (lf 5704933395)) (node (lf 3178773) (lf 1071975469308297248) (lf 3178773) (lf 3178773))) (node (node (lf 119307280507017) (lf 7379400274593406222360) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 1035927976699150390) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 8781343810401557757964) (lf 14967062686) (lf 14967062686)) (node (lf 3440961) (lf 7674737340853250474026) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 127557308121156) (lf 11074117765)) (node (lf 2214797329) (lf 7527046286976412385308) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848774) (lf 981901273039814740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164705535475754) (lf 8781587009179482718228) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1187979) (lf 9060679720) (lf 1187979) (lf 1187979)) (node (lf 1035927981531652230) (lf 1053936877918584872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12248998395249496195084) (lf 1044917586049024008) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974903) (lf 8781541976481743814682) (lf 974903) (lf 974903))) (node (node (lf 117108257235091) (lf 112159515148364) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 14497259730) (lf 127556100620296) (lf 14497259730) (lf 14497259730)) (node (lf 3293467) (lf 999900283352629284) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576584) (lf 1026904284635398168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515702) (lf 918836584336949306) (lf 1515702) (lf 1515702)) (node (lf 6913024035) (lf 1044931879968833548) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 118759067516976) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79790579942186610048679940) (lf 3473791) (lf 999917878088810570) (lf 79790579942186610048679940)) (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 1053962166686400598) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 828753600967917590) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 94567329103916) (lf 1140957193) (lf 1140957193)) (node (lf 129204361732267) (lf 1035937872303685672) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 7453205256490795139080) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 747685503637438496) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 128649974693899) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 94566053756972) (lf 1466419) (lf 1466419)) (node (lf 14564262040) (lf 127557845450760) (lf 14564262040) (lf 14564262040)) (node (lf 3522857) (lf 972874287675736102) (lf 3522857) (lf 3522857))) (node (node (lf 120409073868947) (lf 8633895965198249279512) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 102262635151418) (lf 104466155389082) (lf 104466155389082)) (node (lf 59930162274341) (lf 828744804740546580) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 108863999754308) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1071971072872398928) (lf 1204357)) (node (lf 87971467575444) (lf 918817894920978456) (lf 87971467575444) (lf 87971467575444)) (node (lf 5570617411) (lf 1053952271081717832) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 1044923084412551188) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 83571944390680) (lf 1155085) (lf 1155085)) (node (lf 6778331173) (lf 8486421093999130017820) (lf 6778331173) (lf 6778331173)) (node (lf 99740291233317385855918090) (lf 630578719186059272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958065) (lf 127557845565462) (lf 1958065) (lf 1958065))) (node (node (lf 7674638256168252833928) (lf 1053944574500093963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926672416805) (lf 119854821228584) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858317001) (lf 972868788104249352) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 999903581619077152) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 1053968763756265483) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8043699250522946633782) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 1044949473899970598) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 118761216000080) (lf 2483101701)) (node (lf 12819095707) (lf 1053925883742339096) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150469) (lf 1053954470104973388) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638257893) (lf 891794094777991188) (lf 15638257893) (lf 15638257893))) (node (node (lf 6346382602072256233604) (lf 1053928083772227612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 8486529180390187106332) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634058124478159274122) (lf 972858892499451912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 6494019610548032061466) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 109960223457352) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 7822257251347178405932) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 891813890416492552) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 972868789983297572) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394325) (lf 8043483061248158040088) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841239) (lf 8634058111277509328950) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376005665) (lf 7674566187574735667212) (lf 6376005665) (lf 6376005665)) (node (lf 3457347) (lf 127557845729322) (lf 3457347) (lf 3457347)))) (node (node (node (lf 73735) (lf 3219847) (lf 130856380121156) (lf 73735)) (node (lf 88521223381137) (lf 8412490002516081475612) (lf 88521223381137) (lf 88521223381137)) (node (lf 927851487757353094) (lf 116556286312532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411962059) (lf 6125012669280108625942) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 837764092583575563) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 918836583665713192) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 7305604282303086018568) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 1071975468905644058) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235077) (lf 1026937269984591883) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 8633995055385167888428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497259668) (lf 999873890375729160) (lf 14497259668) (lf 14497259668)) (node (lf 3440925) (lf 7674737337554715590692) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 6715389545532692463640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515672) (lf 8633995063081749282874) (lf 1515672) (lf 1515672)) (node (lf 15772459235) (lf 909828289194442764) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 1044943977012838448) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869320014209030) (lf 85770966892555) (lf 1071975472529522768) (lf 79791760605869320014209030)) (node (lf 11208532131) (lf 7822257242551085383708) (lf 11208532131) (lf 11208532131)) (node (lf 128107668971721) (lf 125352379449430) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076833839) (lf 891813891356016662) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 918834384642424843) (lf 2214731785) (lf 2214731785)) (node (lf 102816082649251) (lf 112155958018088) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 1044923083607244808) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7305676353091263610912) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 8053768203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417811) (lf 981879284820557868) (lf 417811) (lf 417811)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 7822257240352062128152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 981886981401952314) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134568224772871192612) (lf 828747003763834900) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359067) (lf 122058139484228) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 118760544862278) (lf 286725)) (node (lf 15944730714125) (lf 837753101628162072) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 1053944575440011322) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369781412) (lf 6051252713483388846100) (lf 15369781412) (lf 15369781412))) (node (node (lf 900803497552822404) (lf 126452897726475) (lf 1071984269562069086) (lf 900803497552822404)) (node (lf 12013854883) (lf 8633913981795782049820) (lf 12013854883) (lf 12013854883)) (node (lf 972891882211819656) (lf 1026940569861783642) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943847) (lf 891795194289618966) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436219409) (lf 100064887242806) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 116554004594728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 7674584199774221926408) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 104465953980448) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 1053962166686400523) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 7527109351664846848054) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 6272559594774731063308) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 127555698212902) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3408231) (lf 1071978769453793374) (lf 1597575)) (node (lf 2214846491) (lf 8634031073187070640152) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1035937873511891016) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 1044926382947483668) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 837755296490422283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94569074278532) (lf 8486457122796149047324) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1044912088490803208) (lf 120410282221763) (lf 120410282221763)) (node (lf 1712305) (lf 720660607338283034) (lf 1712305) (lf 1712305))) (node (node (lf 5570207763) (lf 918844284206678088) (lf 5570207763) (lf 5570207763)) (node (lf 11068532857727317475340) (lf 6863008545114027376684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432081) (lf 7674611221371986198536) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 972886381901168672) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 128651921129578) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 954863182332723254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 6272586616372495335436) (lf 6376054815) (lf 6376054815)) (node (lf 3440955) (lf 972874287944171562) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 127558248546398) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 954848888546983964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 981896877006602316) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227))) (node (node (lf 647185) (lf 109960223064104) (lf 647185) (lf 647185)) (node (lf 88859811120685952352403462) (lf 1053928082765594652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 6124994647185017716744) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 8781442897289941483546) (lf 2023543) (lf 2023543))) (node (node (lf 5704425491) (lf 1026932871938015243) (lf 5704425491) (lf 5704425491)) (node (lf 7449468967) (lf 837764096744439852) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1071957875511640072) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 7674638258362913259556) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394313) (lf 774702701744554008) (lf 119307817394313) (lf 119307817394313)) (node (lf 7010591510958326464662) (lf 1053942376416755766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23622975520) (lf 1044926382410612748) (lf 23622975520) (lf 23622975520)) (node (lf 3162439) (lf 936849889374634032) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1044949476047454278) (lf 1237127)) (node (lf 88521290481808) (lf 7379517370382741323804) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 8634103163766457532500) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 828750302432985110) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433735) (lf 981879282806915079) (lf 1433735) (lf 1433735)) (node (lf 58826892337187) (lf 1053944574500093992) (lf 58826892337187) (lf 58826892337187)) (node (lf 13960323212) (lf 6051252706886319079432) (lf 13960323212) (lf 13960323212)) (node (lf 3080313) (lf 855774099891585056) (lf 3080313) (lf 3080313))) (node (node (lf 954846693886673028) (lf 116556286296075) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 26941055115281) (lf 8486457131592242069548) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248672326) (lf 1044943974328483848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211559) (lf 1044949473765752868) (lf 3211559) (lf 3211559))) (node (node (lf 120407194837147) (lf 8043555118842196099096) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 8486457139288823463994) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 891817189219811340) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 12752191556) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 936859785516154954) (lf 548875)) (node (lf 1279038238836817932) (lf 8633977029991542095896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475229728) (lf 8633995070778330677320) (lf 21475229728) (lf 21475229728)) (node (lf 56631493189671) (lf 828750302298767380) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 900803497418096664) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 8043681221830785957916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1035953266674679908) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 127553415708694) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940557) (lf 918836587893719098) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 116556286296104) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 6494001586253917896712) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 936849888300892192) (lf 3383707) (lf 3383707))) (node (node (lf 711652314142883974) (lf 119854821228555) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 8633913996089433210934) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 666609715228344332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 891803990382641190) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3391851) (lf 14497071172) (lf 1335443)) (node (lf 6375596059) (lf 83570937479192) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128323) (lf 8412670172889455689804) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805189808295) (lf 104465953882132) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 954848891969896476) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 1026906483659030556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509461699) (lf 5903624711100845686792) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 972865490777276442) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 109960223178824) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 819749695953223724) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 1044949473497317408) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349911) (lf 6346382606463792283672) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 954863184614424630) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 7453178237092054122508) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 127555698245674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 127556636950596) (lf 10000343173)) (node (lf 2214830105) (lf 6715389547731715719196) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 8634112166567665778764) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076801099) (lf 8781541973183208931348) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 9060401192) (lf 647199) (lf 647199)) (node (lf 819750800901554310) (lf 954857684640038952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 7674521149379438624776) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147447) (lf 891797393312874522) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704425477) (lf 1053954472319729740) (lf 5704425477) (lf 5704425477)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 936853185225162760) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163))) (node (node (lf 7969714099905612644488) (lf 954846689523728408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651826838) (lf 8633977048683239768122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778806339) (lf 1044928581433901068) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 891817191635730480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 1044957172628963398) (lf 40134925950981)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1053958869091172436) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 8191075027137100775446) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 90068884532267569981440010) (lf 109956934729768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 855771899257683976) (lf 6376005711) (lf 6376005711)) (node (lf 25636552814) (lf 6494001599448057430048) (lf 25636552814) (lf 25636552814))) (node (node (lf 30238247673875) (lf 126453166162006) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 1026915279752052780) (lf 11879702701) (lf 11879702701)) (node (lf 14564360392) (lf 8191291192222633558024) (lf 14564360392) (lf 14564360392)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 102815008776339) (lf 7379517368183718068248) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 1026922976333447226) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 999917873928060940) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 14497071288) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 118761215950928) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 8043699234030272217112) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 981894675970048072) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 7674566191972782178324) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1269899) (lf 83571944112152) (lf 1269899) (lf 1269899)) (node (lf 3020234789) (lf 7822338307344378200092) (lf 3020234789) (lf 3020234789)) (node (lf 58829979607107) (lf 5682227753418909384712) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040927441) (lf 7674755344256643710998) (lf 16040927441) (lf 16040927441))) (node (node (lf 11879587985) (lf 981886979388424203) (lf 11879587985) (lf 11879587985)) (node (lf 24741897609229) (lf 8053768232) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 7305658325498614562824) (lf 5436448841) (lf 5436448841)) (node (lf 3260681) (lf 1071957877122252832) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 1053967664244621323) (lf 1253401) (lf 1253401)) (node (lf 20669939732) (lf 900819989085880374) (lf 20669939732) (lf 20669939732)) (node (lf 122060489179290) (lf 972858892767887372) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506485) (lf 7674737338654227218470) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3285391) (lf 999907981678854214) (lf 1089541)) (node (lf 12819112095) (lf 8634103130781108699160) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 981896874993303628) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 118759605043220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479093893) (lf 1026906486007955484) (lf 112710479093893) (lf 112710479093893)) (node (lf 56627600613411) (lf 8412697168098940895260) (lf 56627600613411) (lf 56627600613411)) (node (lf 8634004080183119200394) (lf 666607516205088776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1666396739890462770) (lf 747682205102555162) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 1035937872303685643) (lf 10403111059) (lf 10403111059)) (node (lf 95119165653132) (lf 8633895976193365557292) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 1044931879700398088) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 8781650066171335786528) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007063) (lf 7526974227183351070744) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 1053942375477067830) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 828750301761896460) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506497) (lf 1044943976610185258) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 1071971067906097220) (lf 11074183301)) (node (lf 270361) (lf 7822194192156302082076) (lf 270361) (lf 270361)) (node (lf 98531217821735768159698950) (lf 1026937269984608340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535279146) (lf 999917874464931860) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187975) (lf 8053391371) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 94566053412904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386380) (lf 5903651732698609958920) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986798679) (lf 8781587012478017601562) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 918828887755554860) (lf 12819226791) (lf 12819226791)) (node (lf 118761551708308) (lf 909801896486141960) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326235) (lf 127555698196516) (lf 3326235) (lf 3326235))) (node (node (lf 7969822190145161560200) (lf 1035911484024356888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416630936) (lf 8043699252721969889338) (lf 12416630936) (lf 12416630936)) (node (lf 7181459523) (lf 104465953816588) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 127555160539184) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 127557845991498) (lf 79791760533807327459983364)) (node (lf 3422871587) (lf 819740902141902876) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906183) (lf 119854821228630) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 8191102048734865047574) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 837769590141796363) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 1053952271081603112) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 7674566185375712411656) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7305658338692754096160) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 128652189450326) (lf 47830836371475) (lf 47830836371475)) (node (lf 450611) (lf 8412697176895033917484) (lf 450611) (lf 450611)) (node (lf 119311240331416) (lf 1071975467697684488) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162411) (lf 1044931881713664038) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 819738703118647320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 8412697184591615311930) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603340847750594628) (lf 7305586274501646270484) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408215) (lf 111063023042628) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 122060287705182) (lf 1335429)) (node (lf 87971467575436) (lf 954846689658306584) (lf 87971467575436) (lf 87971467575436)) (node (lf 97322144410151951708749891) (lf 109959216545864) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643239) (lf 8781370836397368541204) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 42334217707533) (lf 83570936971275) (lf 42334217707533) (lf 42334217707533)) (node (lf 6778363941) (lf 8633995046589074866204) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 7305541231908302716936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 1071975468637208598) (lf 16040730801) (lf 16040730801))) (node (node (lf 1204243) (lf 1053944576715079738) (lf 1204243) (lf 1204243)) (node (lf 59926672416781) (lf 1053967664244621352) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448525) (lf 8191102041038283653128) (lf 14027448525) (lf 14027448525)) (node (lf 3195149) (lf 891800691847757856) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 126452897874022) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 8412634131997808754742) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 675616914483101708) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 999917875672891430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 127557309022288) (lf 4630585349)) (node (lf 14966579355) (lf 774704900767809564) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021381) (lf 112158239801420) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608659657) (lf 909808493555908628) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7526974222789667537028) (lf 1053928081825431563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540137507) (lf 8634103132980131954716) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 8191020976244990836744) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 828755800259641370) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 109960491892808) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 837764094462738476) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 936849886690279432) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 1044926384021225508) (lf 3211543) (lf 3211543))) (node (node (lf 101715094446217) (lf 8412417942723020161048) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 981884782378696758) (lf 100617327796375) (lf 100617327796375)) (node (lf 23623090256) (lf 972865489837752332) (lf 23623090256) (lf 23623090256)) (node (lf 3178821) (lf 1044957170749915178) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3375485) (lf 1044946177512521798) (lf 188423)) (node (lf 725166411895472272) (lf 8486276978811053899804) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486430125394151096454) (lf 8412697198885266473044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 6272586621870053474326) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 26940786647049) (lf 954865381221548072) (lf 26940786647049) (lf 26940786647049)) (node (lf 13960323274) (lf 7453178234893030866952) (lf 13960323274) (lf 13960323274)) (node (lf 16577773750) (lf 8781650062872800903194) (lf 16577773750) (lf 16577773750))) (node (node (lf 117108525670533) (lf 1035944469373550603) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 918828890037256236) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 127552476184584) (lf 52232641470487) (lf 52232641470487)) (node (lf 3473693) (lf 972886382169604132) (lf 3473693) (lf 3473693))) (node (node (lf 85232590831888008332066826) (lf 6862963498122637312024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 918836586618650682) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 936849886958714892) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 972891880533131312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187370117) (lf 9060024331) (lf 1044957173300052048) (lf 110511187370117)) (node (lf 11476967587) (lf 837755298369716252) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 1053968763756265558) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960495) (lf 118759605059606) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 129204361715875) (lf 981896874993221672) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 828759099197227040) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 9329115222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8634103141776224976940) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 5682263784414951669772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 8043618172539877081226) (lf 837753099346460696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 860289795624386718) (lf 8634103149472806371386) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603340847750348836) (lf 693635711039127572) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3391835) (lf 15570763844) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 999907981276201030) (lf 548869)) (node (lf 18143888187405) (lf 7527172385566955733016) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 7822338331533634011208) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15571132580) (lf 6125039689778361270292) (lf 15571132580) (lf 15571132580))) (node (node (lf 900803498022609030) (lf 9060679691) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15235080355) (lf 837755300651417628) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 1035947769116541018) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 909809593067536406) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 900822189115768890) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 1026937269984591912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 972867688592605192) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 101165807730720) (lf 3449251) (lf 3449251))) (node (node (lf 100615985504407) (lf 1053962168901124186) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 7822257256844736544822) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 6493920523659648335884) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3424615) (lf 130857454469230) (lf 1204363)) (node (lf 2214846487) (lf 954846691940007960) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1053952272021405768) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8781397857995132813332) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136196747268) (lf 900805696441352220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125355869642914) (lf 8634031075386093895708) (lf 125355869642914) (lf 125355869642914)) (node (lf 129206375243971) (lf 8781280757807751200776) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857454665904) (lf 7305631313796454940698) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1812127763) (lf 918844284475113544) (lf 1812127763) (lf 1812127763)) (node (lf 11068532859376786243596) (lf 7379517379178834346028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399313) (lf 828759097586614280) (lf 14027399313) (lf 14027399313)) (node (lf 3162383) (lf 8191246169420499304480) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 128650914381835) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 8412670160794827784246) (lf 105015777091763) (lf 105015777091763)) (node (lf 778319) (lf 828747003226963980) (lf 778319) (lf 778319)) (node (lf 3473723) (lf 104465954062378) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 1071978769856446558) (lf 4630683653)) (node (lf 1318945) (lf 85767678656540) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8486529206778466173004) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084363) (lf 972886381095862292) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253963) (lf 109960491499560) (lf 253963) (lf 253963)) (node (lf 100617059360931) (lf 837764092583575592) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 104465953931290) (lf 991351) (lf 991351))) (node (node (lf 1946361877) (lf 1026932874555457612) (lf 1946361877) (lf 1946361877)) (node (lf 11879702699) (lf 7527172396562072010796) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 104462732001288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3424537) (lf 972874287541518372) (lf 3424537) (lf 3424537))) (node (node (lf 119309428072601) (lf 819738698689347608) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651925158) (lf 7822320309438543102010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 7305676342096147333132) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 118759605272624) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3506557) (lf 999917877820375110) (lf 1368199)) (node (lf 88521156264080) (lf 7527091322972686172188) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120453701) (lf 1026937271326900308) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 7305631311597431685142) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695879) (lf 981879282806915083) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 102262634922024) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 6125039683181291503624) (lf 1695823) (lf 1695823)) (node (lf 3113068) (lf 7305649331493499338784) (lf 3113068) (lf 3113068))) (node (node (lf 954848892909928580) (lf 119855827861590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288702993) (lf 8634031084182186917932) (lf 3288702993) (lf 3288702993)) (node (lf 12618104422856248672278) (lf 7674755336560062316552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227943) (lf 127557845680164) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558611) (lf 8412490000317058220056) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 8634031091878768312378) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 118760007630860) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 108864403341382) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 118760813297738) (lf 286739)) (node (lf 1279039888305586188) (lf 900803496411463704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 21475229728) (lf 918844283200045128) (lf 21475229728) (lf 21475229728)) (node (lf 65428391780423) (lf 855771900062990356) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 900803497686532120) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 8486403079600620503068) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1053967665184194660) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 7674737329858134196246) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715081) (lf 954865381221548043) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 125351037157416) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 828753600028393480) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 118759605141536) (lf 3178761) (lf 3178761))) (node (node (lf 819738705199775878) (lf 119856096542810) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 837769598262853778) (lf 837769594302578742) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 7305577262904345001996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 936839987327434790) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3441003) (lf 909835989131280454) (lf 1597587)) (node (lf 6375596055) (lf 8412697165899917639704) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 8486457149184428113996) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394310) (lf 101165002424340) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479126669) (lf 954848888546885643) (lf 112710479126669) (lf 112710479126669)) (node (lf 125355869642884) (lf 1035913683047989276) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314800843) (lf 6124985639985762959368) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 738675005847797786) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 109960491614280) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 999917875270238240) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394327) (lf 6715317487938654404632) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 981884780365398070) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062734) (lf 7674539165976971395084) (lf 14967062734) (lf 14967062734)) (node (lf 3375425) (lf 118760007876650) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 118761215098948) (lf 11074084997)) (node (lf 2214830097) (lf 6862963500321660567580) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 1035940072535146572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 119852807553035) (lf 647215) (lf 647215)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 972859992011096072) (lf 59928551661581) (lf 59928551661581)) (node (lf 974951) (lf 7674737332057157451802) (lf 974951) (lf 974951))) (node (node (lf 83418980732527781374738436) (lf 112158239719431) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 8633977040986658373676) (lf 11745452199) (lf 11745452199)) (node (lf 186922681532436) (lf 118760007598088) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 7969822190145161576596) (lf 83568655400984) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 900822188109135930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806307) (lf 7305703363693911605260) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 118760007925808) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 8781650087062056714310) (lf 40134926016521)) (node (lf 3422855203) (lf 8412535038512355262492) (lf 3422855203) (lf 3422855203)) (node (lf 119311039013063) (lf 1026940568519524438) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693645) (lf 1044923084546768918) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581133446) (lf 1053936880133685292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96218878664867) (lf 981894675969933352) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 720650711733633032) (lf 7449747535) (lf 7449747535)) (node (lf 25636552798) (lf 828753601639006240) (lf 25636552798) (lf 25636552798))) (node (node (lf 30238650343447) (lf 128649974693895) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686289) (lf 1035922479141011500) (lf 11879686289) (lf 11879686289)) (node (lf 14564360344) (lf 1044949471886704648) (lf 14564360344) (lf 14564360344)) (node (lf 3375401) (lf 828759099599880230) (lf 3375401) (lf 3375401))) (node (node (lf 120407194820755) (lf 7527091320773662916632) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466155454634) (lf 1035930175722405946) (lf 104466155454634) (lf 104466155454634)) (node (lf 59930162520133) (lf 127557845483532) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490133) (lf 122058542874718) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 999913478834339920) (lf 1106053)) (node (lf 88521223348365) (lf 8412634115505134338072) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570601027) (lf 1026930672914841672) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219110) (lf 972865490374623252) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1400971) (lf 1035911486239457304) (lf 1400971) (lf 1400971)) (node (lf 55528357437477) (lf 918820091662532636) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 5903588682303826657288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927409) (lf 972891878788300822) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027071633) (lf 1026922976333217803) (lf 14027071633) (lf 14027071633)) (node (lf 59926403964965) (lf 1026940568519524392) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 7453232278088559411208) (lf 5436416017) (lf 5436416017)) (node (lf 3293449) (lf 891817190561988640) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 125353386246244) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328146415636) (lf 7822338321638029361206) (lf 169328146415636) (lf 169328146415636)) (node (lf 120410617757850) (lf 8191020978444014092300) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 1044943976341749798) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3309935) (lf 127556637933638) (lf 872488965)) (node (lf 14966595743) (lf 1026904285978066968) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1026932871938097228) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266164902) (lf 999900282278887444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 1026906483658555403) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628003282983) (lf 8634058096983858167836) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478226456714) (lf 7305577260705321746440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 7674593216869081333786) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1053952273028038728) (lf 12013723795) (lf 12013723795)) (node (lf 96768634421388) (lf 819749698234925100) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151171) (lf 104465953783816) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 828753601907441700) (lf 3227925) (lf 3227925))) (node (node (lf 88520954912905) (lf 7822122132363240767512) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669463) (lf 100063611895862) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966964382) (lf 720652910756888588) (lf 14966964382) (lf 14966964382)) (node (lf 3522881) (lf 972888581595545642) (lf 3522881) (lf 3522881)))) (node (node (node (lf 738671712145571973) (lf 3539321) (lf 122060286967876) (lf 738671712145571973)) (node (lf 270353) (lf 774704903586414620) (lf 270353) (lf 270353)) (node (lf 127007083520195) (lf 1035944469373567060) (lf 127007083520195) (lf 127007083520195)) (node (lf 13355929156955920744490) (lf 1044957169273520148) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302673) (lf 9329115176) (lf 1302673) (lf 1302673)) (node (lf 26940786663461) (lf 100063611633704) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 6125012661583527231496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986798647) (lf 999917874867585050) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657349) (lf 981901273039798283) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 936823494653018120) (lf 118761551708308) (lf 118761551708308)) (node (lf 3375389) (lf 1071957877390688292) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1053925882802274328) (lf 1269787) (lf 1269787)) (node (lf 12416630936) (lf 8412634134196832010298) (lf 12416630936) (lf 12416630936)) (node (lf 106993846205060452603936802) (lf 101164465553420) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3342667) (lf 7674737344151785357360) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 999917878491463760) (lf 79791760605864921497911300)) (node (lf 6644097059) (lf 7379535384781250838556) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125705) (lf 1035953265466703958) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960551) (lf 104465953898518) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 109959216431144) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 972865489569316872) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 1044926383752790048) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 8053768199) (lf 47832447049751) (lf 47832447049751)) (node (lf 483379) (lf 8486484153190006341676) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 1044957168468213768) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 104465954029606) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 7379535382582227583000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 8486484160886587736122) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603340847750594596) (lf 972859992816402452) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424599) (lf 114361557975108) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 15571026104) (lf 1597573)) (node (lf 86321998758028) (lf 8043735262827291246616) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 8634058121173113978952) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 828753600833699860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 83572212826136) (lf 42334217805837) (lf 42334217805837)) (node (lf 6778298373) (lf 918820093944234012) (lf 6778298373) (lf 6778298373)) (node (lf 113813212455107) (lf 7453115184498247565320) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908945) (lf 6125039693076896153626) (lf 1908945) (lf 1908945))) (node (node (lf 1543675923) (lf 102263642062906) (lf 1543675923) (lf 1543675923)) (node (lf 59926403915789) (lf 125352379449384) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 1044926382142177288) (lf 14027448521) (lf 14027448521)) (node (lf 3244301) (lf 936836688792551456) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685128) (lf 126451891093515) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 65424633159703) (lf 8486421108292781178934) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087631) (lf 7453160222693544607756) (lf 6376087631) (lf 6376087631)) (node (lf 3522871) (lf 127557845696550) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 122060287754334) (lf 1409392645)) (node (lf 12819095703) (lf 837755296490520604) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 8412697194487219961932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 936830091722784788) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 85770967646236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88858040197222780681601030) (lf 1026906485001322524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 1044916486537379848) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 954875276826345483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 8043618180232095678508) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 118759604944904) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 972870989006585892) (lf 3227927) (lf 3227927))) (node (node (lf 119307280490633) (lf 8486204919017992585240) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 8634103147273783115830) (lf 135802505322663) (lf 135802505322663)) (node (lf 23623090208) (lf 972867688861040652) (lf 23623090208) (lf 23623090208)) (node (lf 3195205) (lf 104465954111536) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3391869) (lf 8781560015069509140550) (lf 319495)) (node (lf 725166411895472272) (lf 8633850931400998748188) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1035937878814244998) (lf 8634058127770183745620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 129207851638955) (lf 7305604289999667413014) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 1333091880732508196) (lf 102260353220648) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114362968260748) (lf 7674539163777948139528) (lf 114362968260748) (lf 114362968260748)) (node (lf 25233924214) (lf 6125057710773940551712) (lf 25233924214) (lf 25233924214))) (node (node (lf 702645114753925252) (lf 1053958870097805396) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719405) (lf 954857684774584364) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 7674737322161552801800) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 972888581192892452) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957988797898440714) (lf 7379472332187444281368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 172627285393450) (lf 954865381355978810) (lf 172627285393450) (lf 172627285393450)) (node (lf 15369789603) (lf 118759604977676) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 999917876343980080) (lf 3490125) (lf 3490125)))) (node (node (node (lf 684626317392527492) (lf 112159246352395) (lf 127558248759390) (lf 684626317392527492)) (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 126451891093590) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927759) (lf 999900282413105174) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 1026920777309929483) (lf 5435957257) (lf 5435957257)) (node (lf 129205167055019) (lf 1026932871938015272) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 828752500516749320) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 792721499911225376) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524363) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 1026915281094344748) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275530) (lf 5903624713299868942348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 8412553050711841521688) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 1026922977675739194) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108474425509) (lf 7305604288900155785236) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440987) (lf 130854232637508) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p41827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f928f7c72701a1465615782c0907f218441f86b4a2df016c16c803b00e51e2638987888ed7066c07d82db067a1d0e02d8743100e1dac15f800f000a45ba3a1c05b0e2e1d0c8ca5189a3120b0a8f6c73f0e9d45c600a80d122e21bda3bdc8070ef547ae09691e8831f01940c751e980ca09040c647c190921f028f3c27d06651f3e3d687cea30b461406851e580a60cb48f1c27d05491ca639480d0a2f309ec8bc51b780aa46da8f0c1b907b5477e02d80f3014201d48eec7130e3d476e29a859d0b014576033915ca3b30d2c20142e9811e0ba28ebc363081d475643787a390c21e8a8e9c7e70f5a1c92391c77b100e1c8a8e8c10b065e0dc28d0c09302160cbc8d051cf909e1eca512ca25028e05245534a25944a052c4e046e18dc24736373884d10c2217a3b8c83b0ee1472e032812d031d1c2638487eea2bb0d248ae51c9a1ee16fa8e3c6c70dc1471643787fd90c21ff2427c851109d1cbe39780d0a3871fe440888748fd721843f5513386ee0e523d0d1330f41470636885a30ddd46fe1bb8392880f08ec20351bd86fa0f828c0c109230121ae436886b228d46ee1bb83e123731e84436884b0dc11d8e0838762a36f09ec152516181ae03748b051b386ee46ca3b4c05f0e5a1da4068867f05891dde17580d122e21dda3bac8590ee943ae02790ea8ecf21243b3471390921c4a8d3c05f05b6469a8dac05d01a2462c0c051b38726447c1f051b190da1e828d7c11704c946b60758406a3570e4c8d4d1450dc11e1e3bb878706d5437e02690dea34f00e4039471d90b61c723c2c78506d542be35a86e7215e20f28d2c70d0ddd468e3869146a343014c05d519f90b61dda8c4d1890ecd466602f9198a33b089410180d10146461639388590e351d8e049804b01751c16025804d043d1c063e780d10e0a1cc237ac7630ed61bd4380870f0f9a46128cdc72b01a146168c280768f9321243e4519984e60b028cbc4190ac211528cac073000605e28c9c04f21851e1e42d8786a32302648c7c4fd01dd46368c580d0a30f461c068473f90921cfa8c5c73f2313212439551878e5a188c0bc478b8e021e2a8c2c00708a1460e02982a4a303024c10b91608e77216439d517f88ae18fc31746f980ba1be203fc19500fd45f602e803b01f6066c8bdc07322c703448b1870ea2f30d5403383ad05991d4641a8750a2d745ac3b15177845605e28bac8590ec545ce031807e8e9b216c3a647c590b21f128b8c85b0e5107e604a81f88dfb035c1b846f9824e0344394872b0df21bf43a6873f03ba16740bd47418e8220d43b4516f82f201cc8b6c73b22d72164387473590b61cd2868c09921a145a6380876aa2cf21bc416c86110590abe3b580d10e021cba153c2a7003a0aba8b2c273057d1e16068878522c72164393516180a202ea8afc06706aa457613d82cc810b018c042515b80ce0d5413d82cea2b3427436f5157803e00c415251558d9e1bb4386c86b0e1a217642e86e6a2a7144c26e41fd812a07f2200c6c7213d0ffe20080e907fd1e7e07584028e171c2c3cf511fa23e1e828a8c285050e1b0a384c70910a9453e12685bea29b02bc272514b8d921b7a8a4c1d90411451e36386eea21f443c3d05145909a1e3e430878e8e0f213c38387b30811450e1ae84088fc31bd43f08518a283045c131513f8daa112c2b2513d8486100c89dc0ed0b6d449e37385c1224e217a89cc80f0e1244de3da840aa26b0a0401951338e1a1eba898c6d30ddd44be3d7912d84aa102a895c7af0f3321b43cc51298b7a1fac893c86110154496128840aa247056410d47918f22102c38387b2a24321ac88fc86d0f1944761ca90d58dce43543c8506b889641aa88dc1730745210642086b4a2331d6c3f6c8510fd91fee3fd886d0ead1d263848748a22f200c40887a8a22b1fa4889c86d0ff544463fd910f90da212a886c11506e1442e383879d0745442635a87ff10a221023f9c86d0fe5441e1f883f307160c12882c75b220721443c845eb805a00bc2f5510186a20c0a87fc34f060943f625484dca1f71b7c87cc5bd21ef213c428880ca1eb1b4c1d050f38a5a1522878c27f04fa0fd2877c3f107ea025c13e8351060943b6031811100fd43ae0318481010942f620f90bca1d30264282841f0975439e096815ea1cb0dac3b188590f09438e06b80db0b61438606d80eb04bd116e034845aa1bf018c08781b7010143763e58623906a1d0230dc61b0c461b0a86dc0e101ce00ca86cc5fd21af1b9c40d90d590a2218a140c27f05021b0a869c0690a0a116a868c5070975433e0318117038a11f404050cd8a1e03ba865c2370b6143262d085c0a18f043c03181c300fd43160dd857484cf0354071826284c3099c06b8260a187018c23f8082a18303a413150bf80c6044404150bd8132141425945b3846e09722d7c5b301d616ba85dc5010b6942e627f847308b542de373840910be21843d850b5891e19ac859c57f21631b9c3fd90af90da2172856c353060d42ae1418302a1531b842fb884d1033218440c50a786464296373878110762192851c133027a086a850c6c70c7219d484fc6e10dda4276425909b90da21aa84cc6cb0dc5425e09e81f6a12b1b3437150938a7614f401950918dc6423e3568392a11b0df41ef5047a08e40d43088f8aa1170a0c1a782d4a1131674843c5350afd) (q (ReplayFast.packedGroup 6 0xa0401985dd05590bb616d9237068209cc8d3870f0eea46cc17652ad825e08c410881f4a4470d041399222a55703e402184cb01494aa60fa81f9027a1642953c04f0902020a952c21704c14a8e23e8086a54308fc0c6522f8bd248ba94fc5770b614a7628085b6876f0eac1db842388461084361529ba33e0bb28b5d16b05814a6627f845ca21b0d2c8865297a1e20aaa94ac26b22de45ac15f529388ee0202948c065047e03ba947c03708da132c03a928da3ba028a945c4cb0a314a2600d9172a50f176c300524d809a4932942d27d08054a0e1a68370a43f019490f52818686466a93fc0ed0a5149f6202927b870a0fd2906c34b04864832866c243219949e62f08666a4ef104c22752758d0e03ba939c12d03250eee1e083bb0d851eee2858462883b10743dd50cd86b24332938c50b08c149be2ed8666a4db1cdc38f526b806e03cc911526986ee0f7a933c4cb014549961cd83fca187044c861526389fe116a930c39324bf1e3c3d88408a4bb187c231525b82f6496631186fea4af13fc29452558e1e469a929c8110e621c3c3e78077000e113a928c56103011ad63d586b4a49f04043c3524d837a45ca925c17b23da0772391c723014149261ee81daa48f1c4c03b523781fa0cec1879236a48b013c8b9524388261142920c4ff08c548fe1ac8402a47b435c2fd478786761e1a91dc7f9102948e61ee83fca46f09b401d82eb0ef201ca911c0a10e460baa90ac77900ed47d619d91f4a4271b9c908c7b7081545de039916d22ed48261ac8404a3f71e643c651f986760c3c8fac26d0f0f1e1c17551ef821e06dc8efc04d22e546ee423880f0b79467608b8528a32f1f7c4235195825a06328c4c19b22ed0f362328572878b0f1435d83cc8df308b437c517d81164822436c05f232921a602f918890cf1b348dd4769868a1da2432c0f523391c0627887008deb018437a4863844e45f2430c4f3232d217e04591de90b7089c911485980c64852396c0630e5921460349212909301a49084845844e47d23b5c2270ed5210627591f89077022c8fd483980aa0a9203bc05b00ed01ce02d807280f3016c03c407580b601d203dc05b00f5076e04681da857f017c15f40a581160292053c08b014d0bae04782ea83bb02340ee41e1811a0782228c06108a1028604580a08933024424c444f80c2113a22ac06108a9114e0308452858b017c16242c180be0b02161c05f0585060602e818082f701740bd417d80ba05f20bfc05d02fd05e602e8178892f024424b449b8122126a051c08b01450bb604782ec893b024424e41df811a077a419c8511081209e42888268fef21443fb479d90a21e723a3c8510e8d206e428881a9063218442247db90c21f6a3bfc8610efd1d6643087588df7212437d473790921cda408c85923dd1bce42c86f28fa3216441947b990b21f423dbc7b90f6d1eae3dc87aa8f2f1ee43cb47838f721e0a3b9c7b90ee51d863dc8760901f204440748039022200a3fcc8110ff11fbe40887ee8fbf20443ef475f90221d7a20ec83b083920ae41d8830905320ec41447dd90761f7240ec83b10391c0e4368702904721b441547ad90da208a2ebc7ad0bad20de3d688388fcf1eb43f347c38f5a1f0a403c807106d1bde42d86f68f7f216c3df46e790d21b9a423c8670dcd211642f86e690872194373483d90c61b9a35ac8470d69205642286b48f77210c35a4703907a1ad22ebc8150bad10763dd841c802b1c0c00a46ff8dfe005237dc6fb00291bde37b80148de71bcc00a516580be45928bbc12700ba45da918c225246148d6083804b22e543fe04b90fea203025c88050b980d242e2259c0990965030604980c0817f024c05f42cd80ce0b3225ac099096912e604c84b885ab019c16a42d180ce0b42167c067059d0b4e03382d28617025c1854303812e0c0a182c09706090c1e04b8306a157025c8554309812e0c2222ec06908b9062e032818a832701940c9408180c60202043c063010d02f604980bc8177024c05d418d80ca0632041c0630105425e04a909683ef02540fb41f5812a07d20fdc09503f5117e034845e88c301a423050d3883e434a85fc04f217d464e0899192a117019c84552338bba10a2918c08d024208040ed522f8bce00ca916c7930f0320ec3c051a781fa469a0c8c065032106ae03282330356062a915c2d706d501fe025810700c601fa231c06908c548a611b85b6a1c343842db4b6b8b462daa3ebc7ad0fad43b602790eca44f148426e474b90b21d2a912c08b01ee0c6402080a0a447047c0cb8178a443025411e920ca43f08cc077521d84f60aaa90dc185027d42b604b90aca4330d4c348521780c6013c041457d8afa42ba90ac04b0e5b18fc04140d18e5a0342863c04f218d484e23c8082a423046427f80eea41f14d485a520d8232482e28080eea4134614052483581de009c0c64739906a1ce2903c30d06d51f863e2870e8e4f03443f087268e03016c048870123ed48168748638a407168c6395189a31203428b2c34122c9480608c92008fa7216c3e95201812e0d1c07744b7813212da8ffc36f01dd462e068918b02f512ee04c84baa3fb019c1a480eea3f700dc05247798e261de28fbc4e900b610648fb51f980b647de23584508e570344395871300ed1cc639880d0a3eb016c0cd817aa3e718ec15551f18e26) (ReplayFast.packedGroup 6 0x2134a08c78f226523ae04c809711d523be8d4839491d719bc33588eb24de23baa07c0930032025c014940d85560cd2a05c093012e0ccaa04c81d0f25501e1ba8147072950161ba8394a807050410f5401900e1cba4cdc99b0dcd4ffe86a91bea7fb1e3c8df53fb8b9617da4a3c099012e19b43388946a7f3123c32853f78a5e152a9fac099012a4faa88dc6d922354fce2478656a7e3152c1ca93ef8f2e1fc29f6c093012a08729f5c5390b2d1e9e41587a6a7d3210c40e85f4a5f3006401482aa929b4be43294947929a49bc4a353e78a5e168485a53e58d9a4f92885d10b10e14f961d186e30e16215a9f1c5a10b014f8601b807523ba20ea6d7c207040236ba9efc83310e14f764a485489b7b08146de53db869e0a0c16753d9a2da05e29ebc34927912c1e5838af9086a2baa18fc78f10620c7c1cc51558cda19dc8aa53d58cda0b9c42e91b107bd4f4e144828b0d854f46844859d279f1ff49e6c80b0b7d4f2e047833b0e5d4f2613d82cea78f017c13586f2a78b184422953c3824e462a9e0c09109e620429dfc10b065602fa9dec23b07d607d29ddc64506094ee636786eca76f04549dac23501dd4ece08a93b1846e03ba9d7cff908da40529d6c50d08c14eae1a38329275309f418153a788164e963d887b30f1e42464279090a74721ac42553a1a1063e7c3089068a73f172c2fd539da71603bc04a83f4a737130c25f8d8ca56b4ad42275399a38a16029cbc7d700294e5608b81091b25389e19e833f1c4d4e4e02a81648e431d4439080a283b708ac09381daa3e347c428c53918f6e20129c7d1dd01414e364078846a717025c1a880eea7130d541665387823e049c6be5385827607f29c1c6f70e214e063d8840aa31701748c551ed8456076c8f6817a8ef31de4174537f86224df613982e8a6f709b418a82e8a6f3043c0e28080a6ef178c9bac6db0d854dce0588332a6e30cec136830f05d54dbe07680db059e0074041536d847204d40c952e78a0a4b9a8c6c227231a05fa9b5c3eb22014da620183e925094d9e08580bea6cb440c3d95363a12a42743775361817208829afc4bf0b794d7684d86eaa6b70ae47bb5359848e16fa9abc5c90bed4d56296854aa6a71eb440b533f8a5a4cfa9a8c5bf269f203c43a533fa382152c3f6887082d304bc0fa416382d2006c0b153218eb2202a98cc3510809267e29c855289ab13544cf52e7883e11724cdc7610419264640d882e8fb31f6426b498386ea1e5c1c949498fde211a48cc5a10b7d23b629c855489ab135445cc84d238d226633492e689ab20c426a89910ce223b433789490ffa22644cd89830f461d64046808f25c222e49a6891893370234048932292bb1fac40c85f5126b1abc2a445878b56161a48cc3e3123113568e3884d105a1ff43ed88992642257499f9319129210cc49a84d50cd6266c9a4c5db262f190430044d5886624d4048808b09aa190430085c7262d4c6604891c7109a1ff404688992642257496a898310624c64476866d1336176c87e84a90c021a5433053198122471c42687fd011a2264990895d25aa260c42a880f0fd61e8c3ac808f269222e405c934d260a4c6448c5349811a022c97d533f8122471c42687fd011a2264990895d25aa260c425909b105a1fac3d18759011e152429586af0d664d244a4933f1336195c33683e511da24649a692e111714d3605c934b83d6087a99fc6c70bb612a42c8933f0cc14d2644c91c7109a1f6c3fe932112ba1fac2a486b30f1e024404584d309ae145433589350c82266c2ed8603268f0a3c1c95321a64215629a2c5390ab14d0e336865590ba208c32a53418b4616fa99fc6750b361baa99ec37507454cee21987ed0a914ce6421882b0cad4cde35e8600a66b07ac999c4a90b2d4cc62cd9146a65f1e948819132a65b0be41fa532ba63e152a994c5db0cc14c9e2548590a64b1d7c42347d990461f6298ac80b0b7925ae0f5859291334c544b5895d0d8e1b8c42688550eb2203c2df93251172056412a8898a64b0504046808b04194c8e2d08582a6430234048852b0a7216144c1496b82824c842a5852d12d54c86363931f8fde2154371531d8a5e1ffc98dc7ed0a954c6635983e4a62f024404784c90872195c4c8928713354c562d1896aa6270d44201531188821efc3f1530f901620343f5884f0a961aac371530d83d200ca985c15d0ab14c262ef85dd00654c1e28985bca60b152c0a0822109ca091c28985c4a60714e42c851ff86da47fa980d1cf08154bfe0ac8554a5fb14d42c352fb8296083297cc82b10854bde1f292f5a3621d5a979c2f90cc54bc60e0821aa5df21741bb91b107c94bb617c83eea5d70ddc1f252e984fa0c12973c091011e4b5a972c84f105d4b8e96c875aa5c3023404592df84a2082a96ed1db25b71ffc96cc84f0dc54b5e2e58656a5ab14bc2c2440786a20fac20352d380be1f343e4916925a3466c00582c0a59f024427a8810a59b024c08480eea597006c15252c980aa0aaa963c71d0f8d1f8622887e100ed4b1628582310b1616c2961c237022e482a960c05d0ac2218486e8180a57f00fc02e80f5257a216c39d871aa57b081c05052bb8bc2198295cc0f7098e010c8be52b7807a11a422892b58fc201d27eccfd908d23f4a959c04b017906ae09a81aaa56308e409a81f4a55f162c84b52378d86))) (q (ReplayFast.packedGroup 6 0x19c031816d1a7a343c67f8d430d2a351430894d70c7651da0b6c99d00c60704a4a8d708253172c33485f680932674a58804900c6170c406884f0e8e0684094816d1a7e06ec675416d838206e467b41298dca226a024c99d009204a434c80490d4a05b430686128ecb520468f461380c635ca306c1c107b505b6033806500c6343c6638d451a4e09ac11384f90c220b5c080887d28d904a64ce869f0091032612888be809352c40318d6b00c652c46b68d3d0382355c20980491ade05b406486a11a6103260328063199a089c0338d1904d60b5c08080c9025105b6031808b011a21e46508cdf049a085443d4129867a0164394872f28da1bdc8b486130c1a04a409582bf0e0605b442586df1135032603380631a320cf40328ccd01ce038c02c80c9089213c41608d670eca1bdc09394b719bd21960468864933b534c4ce8465295e40024ced4b121f22672795c0651d2e038c06a819503360994795499da9ba11a4a6d94d329623d844ce94df209e1a5482d4f6180ce008c31d92c911a63d8416c82dd1f321a8c7b94f619e763d8416d86a31e8d537e03386110d3e3e62a6ed4db296201a434f9060a9b7534c80094db08ca01a4a579068a9b7534c800846508d252bc82c54d7a1f22672a69d4d3292a395a31bc78f073118ce31b86b70c65534ea5894d700d239143518e2900ce388416d94d2a9b3136c6c754d7a96211a434f8e3ea967038c06a94b2a9a7234c87cd0f9238d4006a5890011c661a7c71c5001a002534ca6ac1bb2911534ea58901f0d3e4052800c065200251e423494d19cf2066c783500180d24004a65cffd08d24022800c0692962533c03386a320023f0c23494caa003018c03484652962533c34a942901ce035429480e31cf616dc7fd4e7b897a01a4033806500b211a401e8f7b1cf63c241a280fb044e01cc3878711259e1c7480084db04a2028c6ec54cfa00653362348ff6a9973de416d8fc0a8df51bc00684549f8701a40338f7b1f861a8c80454c9829e15142b654b1a96252ec2368069292a412aa55c2072955531ea638ea7040a36e2a63c207040236aa384c70921e553160dc8264a9871acc3568564a98301a40328e670332384aa5fc6c70dd552f62548660a97752c4a5cc06300d252546b154b78b1a16d2a5ac0b909c952ce0e38264a96311ac23380e701c6018c2db8d5aa95f07042b954ad8832125a9e1c22b2785504e4268cd58f1e0e4a655c29b237d325ea0991c6992b32546568c93040632aa64acc95192e081466a4c95840e080464a548d81c603540ca8265291952ae051926da4da053aa54d49f1a7548ee2e4923aa79b1e448994e1b8fd64f323f0c013000a1f82444c021002e05949b08021002e0594444889304a2386aa53c2470395529601e807508821efc38854a180d25284a51c46b08da38eaa50c06900c632d665b8467196952360328063291905b60b7816d22e1527e235846d1fe5527638787c5089d526e2358d76a4c30dd493052b788264ada7b8c06900ce018c68a8f399e720b747b8549985ae0b646995497a8120e4a3c4c78906d5525607380e30b6d524e3df843ea923018c6b8548d9be65234659806500c6523e0cb8cc6a91b01946f9806319d537cea46819b033a37caa46ce0d033239923a0c2c50e820602a45c19b1e21522607180d504c933e6032806319a233e40cb8cbca90f018c6a850859f4241b43089084a90b44c420494838f6e21daa40c2d71a6951fe0f5821aa8fb1e3c1ca544384aa2232449d443112551e6034806500c639ec69d819b1e11222e4458897111a2254a3e844b28f151f603380631a1e3dbc16e8f369e830b6c16c8f40a8f70b646b7547980d2018c69d82d91e993f0e03480631a760b6c7e15477802e008c155523b8daa48ec89f54758fe62022a39c481010d001e38a87cb08d6113c0038074a8e3197432f862ea8df0cf4969546d867a21b237ac6f5058151ae1859469870a0fc2a33c23928cb06cc0c65463868a0b02923d2470fc9518602581070101517e00f8025005600c48498556a8bb143422e4f039e060b6c77b545b8d1a1784317545981b603643485457822a098aa2ac33f01ee466aa29d151059907862bd81e0a8a3023c0468d2507d6337aa27c4270d85068e0d1818ca89b163485e540186820b12925c139032520de11581270402065c925477d820e020a175c0610c220244327827305d60b041b2c8370ed90bae1b282eb0efa20de41b868286cb0d94a008682a8970154302544984aa511e98091c68cb7142432d842709695116421882b0ca1288651089bd02922a8a510c14702962882449c8890296224aa21c147029222b241ac0651069490603382cf005203ba244c4892482122aa20c04d010950fe3588396a87b10dca1dc5cb0be94fc635586ad27e150e611a938aa86f19448b386eaa86b12a4271541d8bb25072a19c5db05e6198a26cc8430fba1362a18c4a309c150be2d0857ea85b02e4199542b8ce20a5c1b18326a4f3026404b9278a8533ffc6a284692015509e6878f7908d23deaa12cf6d1efa193c7c3542385723e12a10c83d283f440c1c9516ba2d601daa0ec63d0c01368604c80950b293676a0e8da1097e3672a0ec4c3098e3a22a0dc41922e150669c685be902b2054a0bc7ef0a91251e3398946a82b19d43764dfb9c1a37ec1018d88a827) (q (ReplayFast.packedGroup 6 0xacc129846900d2019ca658f79234e3f72159c0690566532a1cec22f0ac205ea159c25308d2019c7bc846b1fee1c5c3c5870f0fa245d4072806900c6008c34a86a328523f0427c8611067e0b6c1b591990d060c349dd8fa884a701a412982b3293e532c34f900285db08bc0bc42b3856601a417694b320d10bb6159825308ca01a434f8f25209211b483042b380d20acc1768f0100d21a8479442ed809201a415980671dea050412994c101c600848d3833d0e1e1dd478b82ed03fe0e746dc94c7277a07d477d83dd26fd0e760248253056601a417681ff028253040338ef5234e1c5c3c5833d05b603f406a8017240e02ea176c06900ca399c08f81412982019c77a91a70e1e1c4439a871d01fa00e402c814f05da3c8c78e84330856028c6568db91df6479477393c7012221fc26d8f2085db01a4289846d19810ace6af82b3073a094c024819d08ca01a4033806519e23e547478fd7234e0bb4830439d99e2357c03486a120c90bb608f819d00721c4439a94c88567357c1298049033a03ec07180d500d2019c010801703fe081c10082b31f2a37a476780bb03ea0c341ee82ed23420cac7ad8fb322de09ac1a0877885db008407181f507ba01a40338f951fae32dc8d3870f20621dd49de937d1f650ace129806900ca11b4742825308da01a40338f8d044e012408f81ff0042094c2368d790402081c0ce80fb007201a402c82b31bd61a846e78cb7234e1dac3878711073e0e746f2873b277a21146e3808f05da32b440885370922175420e42b384a60124159846d00d21a8482642b38042038c0fa83dd00d232dc7148d5d1c420acc274905c9c53038c01081f708da01a42c685bb2095388665b80e3004207d41ee80691aba0acc27784e90d26417a6aec08f01223ec41f5902e996f01a4010833d06823f349de8fa28567035400b80bb061a089c08f819d01f600e4034805910221ca48c3870f233e01cc8d38d5d056632dc1748fa29af308040348ecc9abf357c113806500d21a7c7494d5f84a6012423280e701aa14a46af8d79097a01a434f86a5033a00e46f58fdb119a47748d34d7981ce0354232852909b601a434f86a50d3241c41a2819d01f601a402c905d1fb64b3c92a4d5f80d2019c34f8f969abb40040348f711a770b647a14cf18b7652c2466c207119932de06a8017065a02ea656c08f04e61bda654c03f119b03d405148978e6e1d3a442c03f01ea52aa129c2530d3e018c0348d648e8f1804306c6bd0ab10f3634f860084a7018c0348d5f1a76094c6b081c719e216eca5c425380c601a423285731ac10126232806900c60124466860d079a388412994af196d094e23280630e8e3574232874709ee019c0328063082632fc66981c10ac252cc1178cfb1a3e1a64034806700c618cc6bc8059068a184444b888508aa1f24129919a8e8f01940318f25295e32a465685610e8e06542b94e21879a1834031816c879b18340348063079a34ec6facd3908ce34f21e6c60d079933d6034806319df33bc67a846719e135be03480631aca35742338d6e879b37d41e688cc9a33119c68c4ca19942119c64d4d319a56119c6984cc980ca018c6648467199937d603194a119711836466846500d2019c720860d1ef652bc710460d9c822334232860d1bea01a479294af1c2537d672088cd00d238c4a6a8f088c1b039c30680d508ca14a471d803d1c8223340248069048e37d4a658fc328f21a5473d900a9beb08a407d80e701aa14a4034806500b252bc6fa8e4b0336391c34a86a31c9a38a427d82db00e61c3c9e088111c86022ca6c460d9c7611b472088cd00d2400c3068e449f330c640524e3b80d239047f988cd1c760f360e083cc9c8339040ca8f989c8311ac234804909ee01a4033806300b24b2411785611c82533ca658f790d2a1a8ca148fc10c2203f416d946f29ad3906466846908d652040e08e40a9030124234846b2592158444a4e419c7e1a7c72052c980ca3a24746c69f1d193f763518fc09f330f344664f2b832a0e6c1ea4f25838e15ca74bc26b057d391e03380691c420cf41a28e290d2e3932713c2e7211932be3cb8398919b0124a4088cd1c4e391c65780e301aa53149644caf9c4e3a5c0349061195e16ec7924e9780ce01942358f991d2e3f7479594da919b520402494d30d3e2332a6dc4f700b208bc2b0888329af03f416d833d1022462c387800300e52336033806529ae3f847cf88cd1d35535e0349068919b158416d88cca9a7018c34f8d729c8f01a4a698e4708d63942a69c0631975389e0348e27200a11ac80a548180d21a9435090690c274a54309547788d24162964c06319ee16ec6b5529588d641e28d4c27310d943e61a09198a0b70b6494a500186ba0b6c7b84f618736101278fd3a3238d389e0318d3e88930cf4135831922fa0294224871f0ece0b026b3c2d728d935160f59468998f46a48994cc19e3a11ac78f4cbd838206ec7884cb18b6e5242657c0e301aa53124cec6ad072921f6426878f280909de13b82750e050126031899d0092525465e474780ca018c654822700ce32bc0348cb700b21a8c34a8cb11982389c08084f90c22068422a800d0022462a0d0c7cb0f92188c8cd800902f501264ce806900c6012469d860d1ac101260d0804907b50686a58899d00c634f40b6c69f1a850126a58899d0092) (ReplayFast.packedGroup 6 0x12c3be4e85847a4aba73dc34f215538c671880bc9c5338a473480be9cdf12dc25a8031084a25ac1844e69803a007c733c30501da12d237ac6110de9393635785849c8f07ac2ca4e4383d639062c986c107e938ee046808f25d538c600f8051268a12e2714c0d901b60c1401884b49c4344141ca420b8dce1d841054973812225cc84489849beb0a741924de982820e626f2c1eb1a05373e88985849b8f09ec1664dbd903617da6dcc2970ce24d5a6d8c34905a535e6016801b055535be1d482d09ad309ec1684d67a5ca1b8a6afc5db0c05357607e86f49aab1b041e54d4ba2da01d23f0c19124e6075237ac7e10de934ee2878d35848616d2698c273280134be02a81669a5710e49cf4d29985619cc5b04d258a5a15a21fec3fd1b7a3ab2691cdf31a7d348636d85d90c5d347e1fa832921dd34666b9929520d1345e0a5933e9a2710e421b8ae8999b00dc6664d11836611f4a304d0d820e4aca682c27d0551340e29c859299eb08f40b44cf38bca00ca1cfc6c7073d33c620a84bf092d33b630f945c99c30a0c87f4ccd81e64e3c0394cc9a7a61b0c32f830a99873ce416d8d3a995b141ca5b4ca98bce129c33043c3822a09921dec09900ca0f0c1de91510d86109c0194ca785f20cc2651c6b70d7a4544650c349059d327e3e4844e90f30444a3947d181c603540dc821104bd1de61ba90ae84a71b7c41f884c82db1844a31404980ca094c024816d0ef211a4745477980ca018c667416d80ca018c024816d04a61de43e894b319851f4603287d129661a7c73747d188d60194a598e688ef3012412987d108d2019474687788fa3018c02480650fa233c466647d180c6019434f8cd28ef30194664846908d63a22309c4671ad9175629785488b871fac40585c4873f456437542bb84d6359a024c16d00920f6a159c707238d076e9c685c4818b16340fb40498b860acc0b681c7032a012408f825308ca039c06a806700c6016430985d5073e076c65182270a5212f426d80c51a2634ac64d833d0202081c654871d0ef1031623280e701aa14a426d84bd044e047c03180590826011c15d80cf018a13e43bc871d119a329434a8ca68577039c06a852909b6018c43c80e701aa14a425e822700ce018c02c820701ea0aec3e88d1f1a1a0cfc34a8d2083b7094c15985c30baa0e7c309816d038e065402481db193e13c40318ced00c634a403380631a22047c07380e3067a337c2b085b7290d327e0318d4a83b7094c15985c30baa0e7c309816d038e0654024811f01ca019c0318059004632846798d171aaa34bc1138413008e040419e87790e9a1c7437b8cad04d6348c6818c9f26d60c0c66e83dd0402076a64fc30d065a4af464f4cdf844e04048c54cb7854a1812650c25302da0acc2e185d5073e184c0e3819519420122658c4e30a51328608f80631946089c6588ca102021a7c69a4cb18d3e019c0318d35067a347a651c0630d3e33ea650c46501ce035429484bd083213c4071806300b2462c3bc85610fa6125c2bb85b10d3e35da1cfcca10122018c1cf84db0d3e35a2650c08b00c621e634f8ca48bab094c2e180630c2634c4159816d038e33d40ca80491946175419e810101ca038c0318d4d10f25144201487980c6355c0238413044e175408f80590ef21c7439a8cad0dee349413588791a0a053c21988cd23ca32823bcc73d0ef21ca2651c5c3056605b40e38cf119e91dee174877b279521fe1cd840690f3018c01081ff04024ef466f47d1823e204439994c88ef3111c0bd46138b861a943508d6e8bab019c0318d191a25170e309825308d20acc0b681c700ce3bcc2e186a50c26094c2348049056605b40e38195023e3bfc8d382db0e1e1cec2ea88d28c27170c12984690092065402c87790c261a9434f8fd48ef3170c129846900ce1a7c7c945c384a611ac2348049056605b40e3819500ce170c7c7846908d6016430987790d423f423bcc46b08d2414a309c22701f6047c8d382db067a1c3c389873b22ea2114225844725a1170e234806919810ff610382011b610ace12983fd056615844bc42b384a60ff41598049033211ac0a0806500c6226c0e682472272170a2eac39d1e3d0ff612982b308d60ff42b0856321f50ff602482b30332094c235814100ca018c44a91c7039a2154123880f0b890ace02482530282019403182b307fa07342ea84471129175615980630092050403283fd039a21e467b82530c2617546b9461380c633dc6788d6a8bab089c03380631a36047c07380e30d4634cc19e81012316158465843fd84a6534c30987d10092047c15980631ad613ac07380e501c6035402c826303fe17546a7877919460e6c1fe83dd10fe03448c587510ac252440ed90cb03d6338243fc06329a621fc6b54ca384a6534c30980631ad6012408f82b309d61de407180d504c617543e88059230e21fe11794ba8fa3019c0318d1b067a0d1469986971ae91de603181050d4234ca2eac08b011a328c1098ce08923203c3da42b380c601240cb82b319ed10ae35c86c1079d05b60b6804902825232159c195291105b61298063056605b46fa441d88ce34e20b6c063056605b215dc03f0116047c11388cd01ea1c7c38d873f0df6204415d8178873f119407380d50a510ace03494cb056603f4129846b0d421a7c7e242b384a611ac03494cf0092)))) (q (q (ReplayFast.packedGroup 6 0x46fa9a6c02304fa47fc19b505f81720bc40f5934d043a164c09981a30d721b0482f83f1287208d41328067259310140dc83ca8f4b1e942c986bd0a8224a4964939ca0a7414c32c539d894a0b8c04c848d273e4e744dc93a118ce4f1636593bb8b464ede9d186e2a74326e462a539f85c62f9c9728c58a71f112c30a52c98f4a24a42c985410d7a1ae4295938f259119662e886770cb14e3e2528099271e4e76855937f25794e3e25084a505c612344dc932b1f620b8c2d1938f267e052c35a86390c6218fc22d538f8da219d490c86930dd618d44388445271b1fdc2b2532b955a31ec0a586c72655264e63b867713254dfe13e8604a6fb168c1288abba6a2470235aca810d6a2aea4c9cbed18ee49a42e889928d6b0ddc93485d10daa1ad2990c43721e54b263d289290b2614ac17192c915624b0498fc7a325ef1ec489252c9a5924b9693487ab25a321dc8e052c9950a4acc60252c1a4d22fc295ec30b01ca00ca959c14b24e54abe5588c810dcb1b948e7d1cf22494a562f9854ca51f4c7c2a449298b26150436086bd0d7214ac49483f0a4e71b2c995492985ea0bc41718928a4cf148c2725255954e31b462c9207a24a1b2c8f6d2d90f6524a62508099094a417c246892900664e7485583fb233226e48b78c5518ce3c045d3516fa34e45bc5568f0114dd45be0a5933f0a9645bc5d851a7957e345c63d5199a33231b462c8f01175521f643e9094a33342848c68ab11e0229ca8c6c14b267e152c5da916f8fe21e5ca0250a1958a345c6404929891a018c034804912e226e4850895920d624a2850c06900ce45bc36390a10dc6213442587eb2136152c37691c1029619dc557516f92f2345c45f497192be22ec68b8970a2b3094487fd301212942ae1518604a0d714843208486a0cb440c1ca505f81622f92829c833105d413611880eea05f052c9974fd5851e0e62433c05d23191e963d284a10132139444492b11f1a3e5c7d88f5b19923f5443386990a421a9434f8eff066e180435f86b70bb2485c1e792e70ada0f4c0e68d232742288a433cfd511123e5c664809909423e347ad8fb109ca4ac428981d70a421a9434f8eff066e180435f86b7242e0f3c2b683d31a4607347e18866a0171b1c800c6770ba2359c32c4fd59112139428981d705c612343528337051e3f5480589b915464004633500b954e31b4800c251274d3f562468fd513723f0c8d98a809fab3f0c8d98a849113139425084a501320fb41f58fd52002148400b8cc901aa019c03280630d3e3bfc30086b7079e15b41e981cd291a2222800c2f503e6222c019811905460cda7edd2e522953f5627284a105c602642468fdb1faa40027edc4e50a26075c25082e301321234292888b1f863f6a800c52511153f7636390a89c6f0e648df814b150938ce7198e0d0b7638da7edc8b5137222ea7ebc04912513f564af89b912b1224e0328063039a224c7284fcd82963f1488c854e9f8b09441044f3584a23cd27e1c14b1f6709442e2932104113e8e23d8fa29f630a0c1a7830a9f53052c1288e0c9f4711bc3194f97803a006c18580e903e93e3606c80d7061600b40fa4cc9825e059a433c9af1362219c4e14be58a4a13923d2c4a1094a136c05b80b10f49264e3d3865891170bc40f880ee8f4b0cac196809b0b1e075c171899311163e3430386050d7e1adc2ec8cc906a63e5c32092e70ada2f941bb83e50f4a1ea4427875f25be471c5544be597ca2f1c5ef8f998cee41aa7c6c1d705c612347cb89b915463e345f14f9797ce2a9c7c6c37725ee4b7a7adc351277a08ec01080ee91170b8c04c848d03e60fb41f582f503e2059c019806500ce257c4dc89590c0e181435b85d9111526e63348f5a93270cac196858f1326181c30286bf0d6e3e349588cc901d20d441a78169079e098c32083d3010615b40e58d231ca2052c4e189b91e0226ba728ce171ca216ec72a4f8d8c0e18142ec828b0d6e1afc04c81f307d607c40b3803300ca019c445c3cf04c60194031864107a652340e5888a9e4319dc2004993865a026c0eb82e3091a264c0f98f8d1f2e3e643348a8106ee0f9455f8f210f493e66542837707ca1e9442791c715893e5e0a592fb0eb6440c3f68f958a963e4e35983949327059c4c94f8d93364bbc5428f5b15013dc6427875a9eb7172c99c4f39a5ca471a4c9d3bd0b1e075c1718099091a264c0fa80e3046200cc9e986c51ee23ce47ad4f719eb619a47028a811c1e2afa7adce05158a2a14707c6e3221e0f8a4c9c1d705e207c407782631c1e264c4cd8f25117d264e33489929c1f22d4702c14b04a2383a4c9c9931176052c1288e050be6384279cc85d133646c441186570d62172c1f28a809337052c4cd4f25a39a471a790c84f238d3c7612881da9e03168c77d4eff8462098a175c33b05d53bee3699362800f03fc0034ef581165152779c22f25811c0607f87009a5719a46954d258d963492020c0411f313b9ea3b906883c308b40f04ecf8cd250f2766c4f927893ab607c92669d270d2c9db4e8f824e47b2746c03f2579161e29a85869adf03e4947486180c2218242fc03710bd0a161428d6e99e313a46784cad847a32b2062c23d0189233601f88cc834708cc0d14e8b826a519a744c24324112166083885890b7017442d483b81e620ea651c61d194523ae33988ea8efb) (q (ReplayFast.packedGroup 6 0xb8c982950b2a225464a8ec6c7017212342d086e3109a21543fe880f264616fc0eb82470439546e17189b8aa331234a8989b918cd4b5e33492d6aa234c14171848d2a2e54444dc8c5caa231b1c05c950f0dc60a3c4268857223e0cdc3c787b70d660d741ca9511081d545e246951593723212a85c7a517c602e4246950b2a2631b42d094c1264650bc0eb86b3043e08740a08247072a1e5440785beaa2714bc24685a1285e1ffc3fe87ed101616fc2a59511848e05049b0550b81724c1462f8c8319121b1ca85950f8dc6213488f878f2a1b1acc1c9550b85362c62a84c6d30dd9541e12c80eeaa07096c0b254f98282075c10f548781ce12ea982c0b9296a287427e9502a52b109c25d511f909a21543f5880f2609381640188750dd52f8e3d28e0517c5445e2e886c904a538de88f926897c70b8c24694871c6e26e488b929517c62a8c0ec92eb0f52200c9915295a90e38dc24682e31372445c94a94c5157d414e2e886cf20a54a560a5848d2639445e62e8ab517ea052c64b8c849c6f0b8c24695071c6e2f9c55381d925d61ea440194f89c6f521ca8382e31c6e2b14542910fa38e443c9344e37891a052c88b852f180a2ff445c878f0fd620c494a8e36a22f076496a911725d5541e5fc8ab718be052c64b8c88a28b45148e355058a120d4ca7e4e4d90ba4ce48898e4ca90f53fca8280ed0976109ca43550586164dfe145937ea9ff53fc18580ed2a0712eca80c4270c0153fe145827d0c0553f61858031097553ee96d94c8a9f3161c62c54f7956e052c7ca54f5a2421bb2a79c52f0dc6213442b87eb0ffa1edc2a592d529e3080420554ef847204d40fb4f958dc621343c787eb1f2953b6358839729d70a3c30254e9a826471a8c6d2e31f892eee5dd852f2319539e3c89404a9cb07dc1f8531ba67220f4357931aa9c7536464454e1937220c499c8abf109a1aa437154df83ae3f125ddc14b191221f45dd4e53a1421b8c42688570ffa1edc8928e52a9bb094410754db8fde153298ed31d2991536685894c8a0df16ac83754d5956e2af452485a105363d4a837c44b20dd50a633b94289cb31e341c94e53956e42245584e1d9c3a39642dd8e5298a716842d18c52a9a7174499c4e058f4a28847025391990a14bc2079391285d533e31b884ca997094456254c98a5e50baa62c52f285e530636392daa97715242b284670b793cd62d086771e692886284849f0a3a03ac06d80e714420cac27254b9a1364702a59c52f285e44542a44a2185ea43a404c848d097a1a9c13184e5016e00cc51085ed0c7619043be8e0b0ada4caca58cf9908023c7c33b85a318ad3e666098c6b1f32316a995d32b0b42168c6388f2117c94cae82b90671fbe41dc7978d710826119c080825529492f9655c8d1718e928861c6832d05e20b8c5f283f1080a28840a08e0b13724cac8d3933f1e3e16846374a219c1626e4510932b98ce51e462e4a21944204fc295932b0b463c7c8d34a21830a15bc5108e509c17382c8508f1f295f16849014be5871a026c17181d707d6332484b8135295e1b0c36287fb17ca317c5538c65161609442d0829b1dd12f965f2943d02964bec3ad9103109e0e6436f829b164552be35b85eb0c3a216431f83cf0ada0f4c4db4e05a8ee3812a55d365081d38163d284bb084e3814a44c601290f18149d0c32d1439381617a87a50976007c1558e04a6c716846444e219372522462e93d12741381e92a8e2126c5381624687a521d212ec0128425084e00bc00f81671c0a0cdc26d809905e202c407783370162026c17a82f105c6381c123943907e251ac1b983d3290e49549d089b927a23172a43d487291326e47108ab527a22ab2710c14b1c42083aa43ce2d02964d8e55b93d11561381e11182f505e20b8c25e8fa9048a0f9c1fd82cd07a6381ca438e0b98da51e462f4e07a91226e436186c51c0e2ad455f8a6f0b424d8a703c14b04a238647098e111c16381c70a84ed00c2119c19e94a1820a1c9aa44ce3302962adc2979198a8f3168478f4fa985ea0bc4171816b047e0fc4a35837307a63ea4a3c948793722a8c62e948184a216847885479954e3194585825105363b927d4d47913723ea455f93e514dd51e67d48ac527ca29ca702ce0528ef0caca39c6a509c951be5518c5d04a24f4462a51eda3da103aa11ca4914e6508c5604e058f4a12ec21382f51c0a0cdca318d238c02287634f84e4936f51bc0e58d23136e2874a2a8a1ea56714b4959546f8396348c7d489b3275f4ebc69f5467a5b64c8aa31d4510975515612893d0a8a3007c1554e058f4a12ec01781f704620fac1f681d7003e059c213842505c6123404d832d0c0a381436186c50ff726e45f28aa30ff631725f2d45125f62ad45f28abea8a31d6c3ab884f22264b543718c849c0b1b0c7028c5f154e1fee96f87fb264538163628e05287b2adc5628be5a5b64b523d2cbe50f4949ce2969272a79726e45ff47e18fc2074a9e3c02301ca0c2a82fc055066d2f9625084a501324f1c82f80b9043e08742c98133279600745f28157061650060748264a7974af40b2825926994f1e04c84a50942417c05c82e3091a075c0f481e5269a0c2c95e8347066e0a3c02a82a3279652d42899361048e26e49ce93c717fd4f2ea5a851326c2091c9ce8c05278f1b1c36f939fa1ee17129ced2eb223e) (ReplayFast.packedGroup 6 0x1cb4a4382f117c6023404582e30132123451084bb01de109421384e5065a23dc1f383fb0d861b143fd88bd1776258247bc4bb005e007c0b3948701320bc4077848d11ee3ea412248f787e20dcc04582e3091a091c7108e0691130bd4a31833691031cb41f68be3011a022c171848d144212ec21284270d861b143fd8985117a25840a5931c90f7035c98f472d85ea2f8c046808b0132129449481f30e5a02dc019888110f6220c0a5820d22324d52396c88912511ad627e85530a7614e425d42efaa8623dca93931305de493439695392a56264ca828fb105c6123413185730d6a13f425d8031084a15640a081a903820f141c786c30d8a1b745fb948113721b7c426878f17112fde21292c08f4f21343fe90888e5b036406d94fc8d6b0bbc47b95432a7254ac4c995051f6243a4171848d0d6a1cb43d389b90c721ae436286db0dbe21343c78b89179b05042ac4b89a2660e541ba8b8893270264145842725791e9e4dc93cb2a2a2afc0ec8f8c8e5b123417189b913261b4439686df109a1ff48448bf68e5b54148748c230f4e41bc64646b585de550c47b95051f6243a4171848d0d6a1ae435e8639179a38b491d91c68d6b23dcaa182ef249a15cca9595272a0a3ec4a9c90e901321ad431992c109764af406d828b0e5a18e436d819307a6519caa281caa58343a421386390ab21b6c0e0954528cd1ad6a8282e3091a1ad49e98bcd0d8a38b436f923b909a1e8c3fe92c12112443c5fc4e2d980a323c6408c891922168c1bb853524751ad618583470c861a9a177c8f72a864934a9595272a0a3ec4a9c948721d20b8c04c848d0ad6148482f84e502be063429586b90d7a1b04849832d04c218e41778403079e0f6c71694811372264c8e3884d1c661ff435a8147211228ba716c3db04c2519c8e38e2d29aa21340a387a3140642344f9524d91ee550ca9395051f6254e4a4390e90132154c35c86bd0a76424c31c84bb05de036c28e840309ca0cac353924d0c8555160a091c7109a1e3c899839506ea2e32926c55b090a49347f65481937252025e6cbcd184d550e47b85eb290e54e417a94c1296a026484995418ab205642908572a99f533c371553f8d62195aa60c0992126154aa44c155006541be33b906e8bd723dc78b85eaa0a70dd48294f1785ea0264a439539212615642a994890ae6054c78b54898a421904272832d0c0d17ae17a809911ee521ca9c90930bd53bc6418886f23812ee60af85588bd723dc1788ef12a720b8ca448553290e12344dc8bb9005e0e3425d83f101b603ac28e8509080a098ca60857309ca0cac353863f0bd60f6c36186c529021b7c42b87b713725124a9ed125137953060a9921a9773123417189b905ea0bc404c905f006615cc213849f0ab205040dd81a9037e0704a9d824507f60f9c36186c529021b8c426878f0ffa0e541ba8bb921122ec2a40cabf29023212a44c8f71de212342a98809291209840dd8558a9130bc417a9539290e0264a6094890ae654f425d803301d60e340a983f1027e0614202553d85e202642468427093e15640d481bf2a7609141f386c30d8a1b8c42688570ffa1edc8449125156154ee07791ff0162149408d5539803e02dca9bc4bb0a3a1392a9ac0eb0809522636386df10ae1edca444809958a322412885a10b7e202c40487fd213654cea1795318d561bbaa60c48d0ad614842ac84e502820cac05b905f005e0e3425d85090d4e18fc2f583db0d861b14a3386df109a215c3c787fd0f6e0e54359942f2913449455b5467958a520464453cf8b7e43de87b86de9de30bd447b948701323b948498ef0a223181419684e49eb744442c24ef191ee3b941f682f5290e0b8c7ad8ef0a69b08c4131931f83ee036c01784ba9de33bc424689b903ae3e367c68aad156a2afc36594669f1b3e3412886c70dc6213442a87fd101e4c8c2df8f978b4631ba7c6cc852646168412893ce9eb70bd404c8559025e3c5e019842729113bc677281d7290e02642468559028204bc01984270d861b147788fc504a21d6c96c8c89264616849e74ef1956e2b14a6093229dcb006c00f8e0f83ee03ac25d48f7813214e425284a10b2623dc22480b903d20794985934d2579268e4d1905e889314e42c98449134704bc2ac44498a72164c47b809909423e347ad8f971f62075c25282e3091a12f40fa92bd20be088c118828b04fa4f4c30286c508b611244dc953313724f2c98f8abe8893112470795308893301456289a3184e323c97582510f521e8c78b8ef11dca1d7c3d8829b053e4b7c224840caa67383c54091cf0dc54c7e98f92eaaa631b94542552f8f6e44925e6d10f1799112607b844891ef1284252809903d607cc1f5888b0a72005c82f806700ca154c2ac815f03820f1449d8049114e456447b493b809224ea49bc049126d417e2a985590ad6057a445c1f305ea14e44458033016213942ac811920bd54b636586e0a9db20f499c91030b8e53b2a95c02d005e0c2ca94c0ed0975549e07480eb29f954961a895238476100a248c491081d4c563fe9314aa2f075c97554ff805e007c0b2511fa23e471a5fbd10f238e2fdc426882d0cb11e9e171848d2a2e53fc31d8bfb190e19643d39268aa2f0b8ca8b552182820e52a8fc0b926c208740a081d7072a54663598584aa1705241ca5487804a521a5f1c7a517c6))) (q (ReplayFast.packedGroup 6 0x52ca738bc5070a0fd420681d70dce3f342648fc29ca725644db8e53273e2a7c335885d21364f2a9f8c2d708114f2e8e08ab2a73f3c9433586c70dc6212c84d91c1152d394e26789591ca54d360a588ba9ca709443ed814b269a19ac37387610f2e103410783730136394c1cb534d82960944a738ba302960e141fa840d03ae1fc47e2854b0eb61acc832440d8ec21edc12883f503ae103496f530f8d6615328b7d16f1579402e3378f24881b026c20683329f2b19ac3348c4a9ca70a3c19a47db8fb60d7441784d2881b0d7420649a59e4a257e3358669153120be14783308b8715b47c044cf92b20bd472984cf05c626dc926927d0b8631b46188aa712be31a41288971182214549cf914a8b8712342e18c33233231aa2e1c48d0b8619ac99c86a90dc1170e246900b185d133e72982f512b226dc41784cf18a22b140a589a5249a25c41288c27086614542e1854e91771b1c7ca47db82964fc495e44d382964fc4a6744cf92b2394c41782f5136e123492684cf11762a7436386e3109a215c3c787db0fd61edc4b8914309a525c604c86410c02181c21382a30065134e54884330a2a134c2a4809b0d664d1c19b44cf85ea4c3c4b881d702961b1c37186e1109a1d643f5820d099e153a4b8d24d136e02642c986bd084a25c48558032a61f052c128930f0b7e168c61d532b84a21b84371884d10aa1d6440792df099a1712417ce5312b20b8c4db848d24fa20bc33592f5263e4664561531f8cd63c9297ac14b29d920be93e82e3136e123497a882ea6371a84303482f953e313c0a58659105e1fb49aa8c3ca5eb4bd48058a9aa5eb052c8058251261e16fc2d18c38a583176431d8602a57b09448f6527d8bb218ec300524d8a8207cc2c9523b85364d5a8d1c4fd09693e4e7c9854c9ca70b8c4ac848d1ca6468c4dc8c312373316433791a78da21b8463651a3985a319462a86d10cd61b8463351998cd6534a772c14b1dca19ac98d4ee5986e094470dc5a31c364d52729c2e312b226dc2468ee5129326e48cc814b1ca6314421c866f1292153a729d3f10dc621343c78f931ca54666562916f95622a74365916e9dcb25644db848d1dca323c63c92b315793b96171918d02963b949f886e10dc619ac4268c370a5a394a8c6ca990cd653828b7c66f0dc144661c29376a2230944850c5a328313ea620f850509693e3636083f09dcb3b9463389b924a93b9685089b9234d394e3f5854b0a92052c7298abd08722a72729c82d25ae20c43358a989c1719dc9dc49b783d6164c7208541084a0bd425a80db01d6436c059821f043a055c13249598e5a390c105c9590bda1cb410590e9097a2e244db80d701d62f9425d842709ca18143008e210c7619042b692171c164cac77249b7936e25643968b890416521c8748e5324aa3b947d480990a120d643d24ee58c761a4c320856d2961394e396820b12b22e244db9487013212f47c6838507f20fd43d28ee510f64d342848e531f531a9c71084e49ca717b487484bd0c7619043508e0b0106394a7c6c5ed21d2482420280d906da098c19986a70c761904705877d1ca715b49954e33990e50a46104e2da42221da710c6a12342181a4dbc9590e5a2e24105848d07de0fcc35f8385071a3b940fb934d199208e427286010c820f4c3be856d136d38760fb927c944319a44184959841612344ac8a209c0f0dd429a90ae975f075c2c149598e5a2564105848d175e381a5f2c231046a0fca5d7ce09175e45bc297852d18dd2ebe334884710ba20c4401909b109a53248e08be5212a2eba703c72d1c12082c7034e09870a0fec1f74e07891a46643558e5292b31cb4105895907e60fd41c58385080a03b41b684bb28a20cc24acc20b091a075c77281f712b2288692a8a211c0e19a4a374e0798a6468a510cc6118ce316c2d086d11c0d2566246872d005a38244ac835d05560cd404d8a21216e102433487b1156a1ff496a4e09a1421b1ca7b94f32879381e33491a49443094496f8e070819264e36891a492b335e4198489387de099e11d81f684171cb41058b89013212942508e4103e607c4456806300d241ac00b8cc904ce15b444948ada3fe23dc150833084171cb472081f103ae12844c98099144238744568e0912b2094404d86690415387604c91ff06620ccc147809b17c62a8c89292df1c0f1d643d84a2192be31b455391ff0666026c51092de93271cb47208993002e332470484db1c0d382600b80232819381e133806900c6005c01188930ada0aac19886a1090d2e2626d86a50665264e04c872d094239040f881f30b1e075c25291ff0f4a23dc198833301b209fc1478d2f0136136c77f83ef07f20d6414086c513262e245f18abf17ef29bc494c929238d2f8e2e586691777435c2fb4b898296266c70e864904a238224c9c3d3132528867b891c6932738cc0a58a73158a1b7c494c375282523de8ff8033111302dc19948818b9619a4a2247a5a3fe4dcc077472d8e5a1e9498287a50e5a2f8c24688812a22544ca8d895a91032614a8989608e5b2f8c3968881121e22bc71d92f525c1220644088c1114a1b1c8dc8e3a9103023404592fb02961d5c8d88e3b12421fee363918c8e5b1cb43fd888109fa136c25d84271a4522063fd872d144212ec21391108ff71cb43fd84fd09b651dc44447fb8ff602c427247fb9102) (q (ReplayFast.packedGroup 6 0x7da96bc4cf097200bc25b80eb01da07fc39182e3269a052c24692d725ea19ac98e8c44a5af26e4829cc4b27ce321270ec1d70fbb0dcc1fa472383ee38741f944d78872220442189b90cfa20743ee8d2b09ae134414f937b01f21c8a772c5a30dd5359e2258d670dc539a63d6884a9acf214c414861498c7091c20545fb86ea1b5c38144cf899e39a477285fb29b62954553866d1552123436386e3109a20b4733927d154917ee73485fb154731b436393bb18b117ee24684cf1cd23b942fd8d670cda49342508099154607ac721859305c6338429586b90d7a1b041f88351060a0074011918d01de50e41fd821d0436136c0a090530f622134437840906ba4b5c33a86770d4e318c8e390d30c7231aa96bc6ed2a121b1c5d650538f1e20b4a9f839498c718fc6318bad20a631aa631c401238e19dc4268c63105a4b5a551c66d15462aa414e85cb1fb9359e5b18b6716d229543638d671c854e3e2e88677271d3b9673484cf1dca51bc636866d04a21b9c3db91d7161951be2678ee50d8e511412886e310aa203c2df85a318b13b965b486c704a21b8c42a880f0b7e168c5af47f9901e1fe43f786d1297539a626785fb1cd2536c04c924d28de3b94a70848d158a298433688431056399c93e8ac2a9c31b1c3718855101e212c3f9884d0fd61b84a70866d152252ec55854e18d8e1b8c42a880f10961fcc42687eb14a2295ca5dc52d0b4652eaa6dc1eb0b261af436094d5a1de1812a37c64128de180430381eb0d7e43baa69c6db079552c63db91d69dcb4d340a584cf296209447728e1b190152c6128814b1c362dca772c66d0dce211c3b087ef04123b942a554818b462aeaa37c5210c82139430087630d7e41ac0349236a853163c36152378c82139430086070d7a1adc029923684bb04541b880e904b939a6a1484cf1cd2323c6408b830da2168c33891a49cd350a473484cf091a50f4a378e6f14c150f663d8b7f0da2168c33691a4a85339a42fd84a1099e50a4926886b287a297ca3bc6711e4921ae36386e318f2212c2d1886aa85339a42fd84cf0942519ca14546faa36390aa33c6691e4950a69269429287b07ac72185930d820fc41a88305003a008c8c69439287a086aa14d44514b5359e1718d6725ad4636057821d2a06087a734c4cf1cd24d340a58c8f17060a743388cae9cd3133c246934d231a26e417186691cd146360a58b7f0cda20f43f6935518f5266e1ae90b68cab091c20745fb8caa390c26785fb13362a9c52a866d1f521234421882b1cce2a948c68aa3136e12d427e8509233146367378aa696b71b24370499b899e17ec4cd8b67186219cc8c6499b8bf619547d484cf091a266c4db84b509fa14248cc94290cda1b9c42187611056399c5ad8c2ea8532d4ca278b64933717ec267899a8183014c060499b93362da46338e6f853a2f8a4cdc9491e4917ee32a8e431f52133c4cd8e6f153a297c33985fb157a26dc25a84fd0a1246645608ac50d921b8456245fb8ce60a7421c8847107a1fbc40d89350bf539be26786551c86266c7d4848d1cde26dc25a84fd0a124664a149463953e2b0ca27c66b1c8150a6a1494458cda3c92a14d31f14a539be26786551c86266ca148a61091a2a7c7378abea853390c4d253cb853a4d0e1ba83929cdf10e43358847107a26e43ef881b09ae0c54695499b8caa133c737934d18a22e0c339899aa4231094a274caf995e1b9a737c6551f52133c73789b7096a13f42849199091a4d34908866b108620ac4cd92c99cce2e02908cb5d189e469e3368e41908620ac733499b813e266c0eb8e40a33318ec96086330d4e34848ae4e6f8caa133c7374ee58a56075c2c94e6f929239a637387610296537c72049498cd225225adce41013e2d6a4dbc031003e26da733c5d10cee19425adc1d725bd25667338e691c52338404c8e6f03d6087407680eb0956436c2c9821f220e0a2435c816503464b2232ac4cf1cce256432a8b5b1dca2d648c6d1a718b13b96171848d137238a4551894903d608743738c49848e48425adc655099e399c4ac82e3189233841718fa9091a2d6a624cb67186231945ac829d27952d6e4dc8c2d16c6252404f919926861b9c4238c630cea1e0c3ef8633064a135c31f8295160d260e4c186e696b32d64338866f16b52d665be867318912526336866b16b119562678e6712b238a467082e31f52123477289490caa2b145c18c51191e07ac10f86730872164c0a088470a56536a32acf9513724ce432a8abf0b8e174433a81eb285232324a4cee5099e399c4ac8e2905c61234a22918d12922af2a22c1eb043e50f60a088baa31b123417189b9231950a631c86b90b253b96267934d1cce25641718ee517063144a148c8e9dcb0b8c24689b91dc950a614e86732797027c85283249ccf00b40178e6692b339a44ac8031136f109c65b4959896a4dfc86d47db80a602f2267c7db12b226dc26793cb18da2a9ca06c6c70dc620bc42b53cb92b226dc3ed93cb152a4c7c55453cb92b21f6c26793cb285230ca9e5d3cb281a50a633594138dce20be3cb87b704a21034207837306ba20bc1c9540da2b22e5a9e5c38527960e142068877238230a29e5c66b081a1b9a9cfd52f0dcd3f3698783969ca70d7419847db92b226dc2678e530fb63f0e56286c70dc6212c84d91c115611f6e12887db18a2) (ReplayFast.packedGroup 6 0x11243fd8a5d14a2174436486771ace295a453cfc51ee2452a224c20b0a7237942c984a1094a07c49268099089222b437288a6934708244d1820b1bca3c94335927d1e422a6a4d1c20b0d8e14e42c981d725c61e921d1d0d30c6508261058de50746268c4d293e70a72164c0eb86690411269610583a313462dfc3368de5157e09448508c7a8413211c128875f179a08224d1c3a30dca082c6f289979e4a23de334866d14b520be4d185210ab2014427247a5979a3f121d1c7a50746128410585390b2607c40eb8de505de026447b8abf117e20ba47bc09911ee19a4a0948f784a2265c8ff833301364b7c3af9136914f005c02489a3114d1e961d1820b1bca0bbc3d248b5870a0fe41f747a58942129429c859303e249346f2940d28ce026445a91ff11ee1e94198838b051e0fbc1fc8bf6905f47fc198828f17c50e8e105924d1bca20bc7ca848d107a217441891030f3a426c3d889a518ca29d455f88c1226216a42d183750da643d42e589b90b4e42bc1ca83a308160d04092819704ae462a632cf95273d26967ca885d10461b9c29c848d070a26941718c65081a399c5614c65870a14e436d91190d8612d42f280db18ca436a4d2c85d104626e432c9339191a171c9ba482f841620bc4d250018ad61552623c5090d4d269610585390b26075c6f29467134a1b1c12890ff26562e72417c6c7105e257e33486e0905f1b1c29c859303ae49346f2882f12be1b82417c6c7070a14e404c8251105e1b6c88c86c3096a179407380db006638c426b833706ba47b2417cc47105e21dc3738c69a38219ac61b4c478d8e1234171932b0d8e40046234c659c620cd426bc539099f01542ac420b89ae082c63684d70416133c632927d18d21b2462f91b9a5b2414e2d08871228d319626b820b18ca414c636947716cd414e26b820b18da1b1c36f88570f6e21343fe878f09ae082c26791b918be123482951b9899e135c1058c5f186212e421384b70a1213f4874848d237231948cc860518da31a414786c90dbe21343c787fd072653ee359942ea9ef0d8c85b54ed8cda53b26e0c4cb1b8153b62d094de8e0f1c1c36f47dd89fa12ec1e6c4270799082e26784d7041653b4246927d29ee318463585a10fba537c3368b68a9ef135c267848d0fba51145b28b610b42415443787fd21122d7aa76d0e9091a12dc25c84fd0a12109c8cc8605051e53b46308c3318d6168433594dea9db471c426878f0ffa0e4c359931f285e30aa105c4d7099e082c334848d28ce318442388032112316aa70c09901da03ac24f8033080a0e341f7420b899e135ca708c5d18ce3c943368b632a3a082a829c20b20a6547c32ac35d0ca9538624684b9084a53b4a7054f38a6a316aa76c66928ce31842d094df10ba31ac84d911922622eb2a70cc67263e30b27edc6691fb6399aa6fce6722ce4152a6cc671106151be20487b10f661ff442786df282f32048448c889d9f10dc7679417103d50ee2968c748f4f1e9c36f537fa1ae50ea99dc29d21b13f4688c840507de1aec60fc2cd0c711cb633890b089af135c267872d21d2307c4db84b9097614742849199091a2c647e88c9129921684367880310ea1bba847d37f06093f4624694c496332de458c8c890d8e1b8c42b87b71f1f0d8c2044c1f891a51bc7c78c1f0ce253145c14f8f96f251dc6444d578f2e423a60fd4c529c51cb626784d7290e43a4246872d0fba12dc25c80ed01b613f42848031005e007c213919912e2181430093c90d42020c60f852f299253143ff8c512676309a60fcc431632307c21985151fa23e3c16d8d568e5b133c26b848d28de1cb4a6f48098d4a52d2396c4cf091a135c40494d901721cb419a828f2a263224363950ea9bf1234a6f94c518a219bca7154df9886402c64454d9956e531456254bb8cde10e49ee546f990653146475439886e15229f3ca611cde2afa9c8c81b0f65257694283f289af133c26b895d21d226dc25d8509097214748cc848d27224f9ca6485a1100621d482a8b810cda211a9f3cb7b234e321a9c8c48d26094c760eb82e307e94c16a629445213f1b1c5bb8677213d3106320848292bb135c4ae84cf290e43a424687dd096e12e427e8509006200bc8cc8971188214bca6485a1100621d482a90b5189d415633b86cf0dd531066438c45184219dc219851520a9257626790e9091a53143ee84b709fa14248cc931f1e423102440c52f27b91f7610584cf2609094e1ba82528dd310e44ae44d789ae133c24693910a5e531498e86690b9622044dc885d05c6444c2bf92d50dd2075c3ee5391891a4e445bd8e6f26394e46a33944516e91f763ee90aea0a7082c396942c89af202426784d720a6133c246820b0e5a02e4a16833506ba0a3c5f18c852722532412387ff26c2440c6f450538d8e082c39680b9066a0a3ca8744d787ba12349f38f95061a414ca6c84d718894f9e36394fb28ce4eee98f8c3ea6f71484a5a52d7829222ea79ac25129cd202679a81ff099e12349a688089e6b07fc96b820b099e43a4246934d26f626dc25d80db01d61474284919904c63cd4336885d2226208c73394c9190d3cd65c08f3516f54dee9a681ff25ae082c267848d02964c7433489b9107a217442382e32206444c3af937b053a0e5c1b994df07e94deea648b7aa63b2dfc642866d29b14bd61c283f51c12))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc106875b0ec2213c37386e320de323a453c1f103ae14e445391ff111654ec1988c8b0dba0a02453c09b1cde229c106875b0ec2213c37391c720df19c45c14fd18a7220bc49b855909ca05040288f978066177c302895d851e4abc8e0863710dd22b610585390b2608246f2882f126e25742ac81410a26075c456927d1f6639be55e8a5f23da2b124aec4a1094a02644458b88915b082c29c8559028208246f28593105e24dc04c84a103e2149407786b50a2612940eb924d115a15cc0ad81c1035200cc17d8b8919161b748a888a70c862572645c2c707f20f124aed42304a23c74a7386711669229e6478abd114e322a456c5390ab237942c9882f126e07c429280ef249a22b44ae815b00660e2c2ef82fb0d86180430286dd0d2a1a8c8db83f906b525766f2924d02be135c34f860690f716847cb45eb828e092ca734209841217ac43d84b9084a007c0178031096e13f406d948721d2082c2468e6f1fa253042ac815920de3e544ae82e3265626e499c85d11919257607580ed05560cd410a895ca0df05644b885729fa3082443d84b7097200bc07580ed0bd6123439182e31fa226e47ca95151896469c2d091369fa317ac104887b096e142427e8e6f01d612e401780ed084e1094018948721d2082c24691990c0a25c4147855902823f443358c45187a303c8378c4e9fa320f48d39103287d39be104887b0bd612e42128031136e3e5425b80ed060a109c28480eb21d21234a0680311fa2210c4158e6f259150366258c850b4242d429a8c7aa65715cc31f9173090d373e2d0905490f721ec55a8dcea46f1564720c1590ae52ad655a820a9b9f21ec10585eb0412521c04c848d26561b0429d84bb01da03ac28e9413212639046e784052a360fba6e7c6690a7612ec28486c10a5643a424692d91b9e4c744dc4e418412082c29d84bb0a12147429e86c10a5617ac8748e4124fa4b64a064e41841217aca4390e901321234a7692df246e0fd40eb8dcf0cda2dec5c08b7320de2d426e7c85d1b9e3902995c48d265638cca068669106220f442e886f22265414a7d87a5053a2cdca87c5a1226154165de8b7b053a260aa06cc8516fe2f042d0866d0da64692719c7dd213e0e2c719532b891a0e14a06932b1c66540ca768669107a210c42e89b91056444c17192c907ea0a740eb87a52a3239067208c86a9db32145bf94ed1919540e36d85e50d8538ce96f855909ca08541fa487b841617ac104848d1c6619a443d954304ce15640a092f5107a217488191132a0651f62d0942f0d56469243dc48d13720b8c1338669107a440c418880b28fa02642ac81412a065414272805122c202ec06c887b080a441aa82c5130b4216f2a81d405177951f624689b905c651f2a7ec29d05362b52a3ed2f50ab1417e028810b017538ce10485eb041651f4aa182670ab2050497a8e33157e3cd45e04e338ab24bd40a08b8909ca02c4a9c948721d2123493e8e2107a60cc414782a129c212ec017842720be180404186930dba1b0c1b98e33072e1e3484d91130b4241542bf853518fd3c5e78b820aa8fb17ac104848d102632145bf866d10ba444c8448c7aa8c716848d252d98d7a1ae496c52f5870a4bd409783f4a81b521c04c838526564e94a069093282702d4272540d89ca4f9e10a8558a74b0fd41f8835106094cae27e86b509761094aa0509fa90e1f744db92df213e139425d8385016a538284fc7dd136e4b7c27284bb07ea02d40f390da97ef03b4a9a45eb841217ac25c84250416427c5fb51ed8d8e0a74a67509f8cd226725fbc2090bd62fdc1054f5b8a2a16f25fbc4b9084a15640a08427091a2674363866b0dc6533c426828f0f1e1ff4302839529f630fa2f5d4670bd52b3e14e8ace84cf1b0429e8bf704ce0fd2707c6b30f492ad6aa18b892969265e70783f28bd708242f5820b132e2ad4aa180b9285a0cd41ae828f274a102255ac2090bd6265c1058ab5238e2134427883120a619b45ba4ab58d8e12343ee927d25be139455a86e10cda427a55ad1ed0a561b041fa81d71eb61b7a4cbc20b290e02644cb95392a862e24363932b28f22ad29ddc84f20a54cae2728e2106620a3c15090930ab20504a6749979026265a971c5e50db64b6296fc9b72a52423a96cc2c90c7147b62ac8141042a1b8c1fa884d06e651f28d3c7231c1f0b8c99c45eba8ce17aa5fbc6c10a7614f470783f6977303ac0fb499d907a440c2ac8141133a1b822f5c209041617ac25c802f084e109400f8bf7177144de35790b4977307fc5dc85530ab24eec2d0825119792fde302828f20c917ae0ff820b17ee17aca0651199af21c8a70ec78f0eb213942ac809b02820e5470e820ca15f1afc1f750658ab23dc60a08c658d8e533a5fbc1ff091a204c792866d16ea09449e88b6c90271f744db84e5097603b406d80eb211e02ec00d87228f4b440c5e6839688930504a024209841614e42c981d71bca08242248813091a49f4a31927d0f4a1d5c3b0909b0dce19ac7058c4e9027082c29c8de50b2620bc25084a5089208249268099102624ec4564813a4fa3794246881314c2469c56148138a7215640a0859303ae3f14128876110261b9c2df866d14af168c5b9444988923c92456c1f1111622b24d2c6e1134720f43569064889319b410585391bca164c4d1882f041249f42ac814103ae) (q (ReplayFast.packedGroup 6 0xdd49ee854f09b216f426886af0a6214cc0a6809d09e616a41c98291062a1bec329867d233532de42e909b108e200c854864d196e469c613464d98a22e8c71886d30b420dd42be864d0dd554de792906f29ab1b1ca9b94d50ce619ac59a55378a5e0dd4371884d0f1e20fc1c9952f8b8e53aaa6acba10cda2ca2a46c7510dfd4f8e9ba93e31e4a31829f1d3751e4a45ba9bad3750ce619ac5b35375986219b45a951a7891e5322847d52f29a932de219888085f7539c65b8e6f26ea46e41c291a727c64e9417d908ea847086c10f8109017d4f8e42388030fde075c8548c45184210cc8798c74a34f46e44238803070a0fd40eb90a9188a30848d384331a5214ac9ee5375a37231848b7cc6d22de30ca96dd52f21de180a694c5d926e932dea738385196e34a400e93a503ae4b6a982c6e70f2e0e4c35686e0a5b71b1c792906f24b34b6c854506fa0de19ac3368b56a15314bc9f1488d80ca523402481cb111932de1c2951529ce49f4a9d8cb70bbe1774a11893700922494498848f260932dea73953b24fa39bc65b860500620a3c25c953704d200c41cd85af0ada117c85486c507820ec436f884d0fd653a473e900f203a40147fc86b306f601741178091082a15842a58181029a4962a9dd4e71a5339bc79294791a514a3e35986ad251d54e636686c9175154de8f182a507160fbaa9ac3750d9a0e82a97c6bf0bbe4e92a73d4e729b607aca94952baa4e16da7ccc56d1f3231b2a94c0dd1c65549e28084a109b9548683c8f310b7641fa854c02d0a8642a2a8fd3e707dd5476011828d05f603ba714c6c71c51546e04a80dd01be1014a375515812a00a49d25513a03a408473e90051f023f1c7d5900f045e0baaa73ce6f0b5e539c1059226a9cf16bca735511831a0f12a76c031003e177465b54e79cde15b410584e309ba024c05a869f0c02181c35f85df0bba43bca1182150426018c03281cd28870124a219481125953868ed859d2629537e91b8552a983141c2db538da71a2032a43d32b07e251f611a821aa8df0fc41f9809727cd50fe04a809707e54fb606980dd04ca4fb2a11d3e70066505e0f393a4a81b2dec8ed8b72a8073c6481d85bb207d4f9e1c5838d00654cee04a8093043d4cae10d821f0212099296fd53709c54b261a383049cdf39bc957c53927ea37940f585970a0e38cc2db51ed8d8e23ba8b7c48f1c6142a61c585df0d853f162ce9315211139be73790a922de3f148dcd1b90cd619b45ae51b9970619cc628516fa2de42a48dbd27d234f321c5bd9155191145be8548e6f0b4249f47e2885d213645bc7189055091e313a8b7c5a119221b3c8d250a99cde42a28a7c159226f15ac2ad5107a0223fec2638de0a1533f1484fcf25213e19ac336947916ad427ea3c906f96f219cc6215051a1361bba7eac52b0d6638827e8c48f29bd3f1626e84e30d3e180430386bd0d7e4f9c8774fb3852a0e4a7cbc1411fa93c5e286845a9cdf02641068507195a16d4719c0e90486441a718c85d222651f2714c14111dd3886a9085589c3b0a041524dc183ae16126b6c7912685322e10f821b1c5212849664b89907a210c8818781072e0c9404d9402956b05044cec247043525c614a9342914f1ec4207488b8b46453a3eec31907310f368e390a9109a1ac466a42ef8d5a525a133c05101750836106826704120bbc1e6848d191e314433788a6879b0bbc1338209041a12e4212820b28f2320c621866f13390bbe177820d04ce12e4213802f006212dc27e80db290e43a4104820b12e2181490b83cd1912314461385150b421cb6828906308d235b21e6c4b9084e1814147842520c90bbe10682670972007c0188209136e0ab417784b70972036c00f80bf09fa2d646448b83191e314414e933b0b4237047b142ef84ce082410684b9136e082c5ac84b9084a2672133c3cd0412082c106872d2a72222c13387dd158a0944177855902824bd4a738bc48fbb082c106872d2a72222c1338209079a0bbc5c4855902821b1c3ee86e3299e213414d8e1d1491222e55a872d879a0824106848d11161cb2453c85d2226505a445c6c71e4a1f743388813a3722de2396cb83282e1cb464747dd8d8e46e464143cd841a1f7410584e524fa0824a43848d079a54e4a5a8e2104ce3c5c2ac833102824bd414782a129c212ec21386dd0d860dcc1cb878d0f2e444c42b91c7282d099ea43809904ce0bd484943cd90264b7c84f838b07ea075c719852b24fa12341e691c719222c8c367946f06c62e0a1e6c84d10961ff484d8585238231ca106c2090416379410685390b26075c92683cd1116323c6288ac50cde211c3af8fc50282051c4768a3b0ad63c7428a8c2691173794372916e879b14e42ac8141079a322c0188025111625c44534c8b813212d407380db1c6225744e0c2a3054200ca4aec607115b1a8419b488b884e20be302828f18c90f3629c85530ab205041e68fa9013226dc25a80e70a12222c41788a798a22b1461385151f65222e320856b090e181c87686a6905f14e42ac81411f2e14e42ac814102b6471c42687591f8a51244e043cd89fa0f3425a420d841608246f2924d0a72164c04c84a5094222b47e8882f126e15642a984e500a200cc0af81bf037607040d4838b0a721564272809b028207c40eb88a70bca1b0c362820d23fe222c4ae8330841b) (ReplayFast.packedGroup 6 0x4caa7e4cf831a823f2473f876b1e21566e28a85c4ab33168c63a55979f023d4416c8d3eab2b560c0ea5593980a19dc60155918a2a1362ac7c2dd05ae343aac6c1e504b2086aac5c69b066156266a18fcb2b0f0b6c7c255858a6a16ac89f4555a12600cc0aa8554ab070f6c1e98187039955feabf8be8ab031bc49dc85a1190d55fe5ee8433179d55f612c8244aaf702e427055799a7e33346ef55778d9e2f0a693cf6f1e82349aabacbe917f62f748378bceaae71e744385571826204cc36149938d8e264aab7c0db01d60992ab6c389078d55ae041825b0109541e12d9506aad308d42015567846e086a68cc0492aca241a42fc56d1a3235cc42f8deeaacb38dc8df553baa765422ab1c2b921e9558684d86f0aabf1e448df55538b423184a86cc212a1a3112aa7c44b200d543628a950ca28b45148df554380ca038c20183c4aa6f15042c9551187b65442a94c14104315436219904ea9e7176c17c94e78cc61a4c30054e392d6391c29f84b4a9b714bc71948dd8092237232bc2e30cad50f60f58596a76f1b3c63f4657891a195a9ccc0d901ae1012328c5cb0ca14abe3689528a31b123c61e516f869610128b3c6db0c611e9621c87a4a1df1e5ca864e33a2de2172703c6d123861baa5b8d4db064d264e36886d3176d21aea4186ec90271b442d5853527321baa3d2c437181d1b6629794f28c971b2c2ce93b6813b027436c864b10d6323a325c7a50db202744098993070a1b043258b71191705642ac464b9e4a19b45b18b3116da2dd429694c50c96094a5b8cf250cda2cc48c689e690271e9440992af16e23c943d248138f4a204c7928b718cda2ad63638b6b276d204e04e86d903d6204c3368b6316da4cfc4accab52901204e0f593a50046204c1f883fb07f2539c29583f5013a1b6442394e30fde152c0a0821b1916091c7198e469027256495787a50db202744094959813a1b643d2916710273c943368b3116da2dd4a8a90948f4b1b6404e943c8db32dc43d286d906e61b0471485588db31e9436c8b710d8255748778b828f4b256436c86c72a6e51dc40946d9a8ce172c3348b71070a1e9459b8b730db2264c7038b7a8f4b25643348b7106e61b0414e87a5107954de4c98b7085df0bbc2fb4cf38bc633caa94d09b0b561bbaa8ec1eb07e154562d593a2a387470c2b34e0f8726075c359858096e32dc4a3c8e0eaa0b19c48775417aa8e476aa06c1030e4d2dc670786c716e24abca0b86711e4a383a5b8ce0f0d8e2dc4a06941792be2de2a06c6710dc12dc6707940d1e4a19a49e28b70a81b19c40f586c7234a166ca9b518d84aa43fa8b3c1eb0fbe54a4a9b50ef853a2f3441e4e338b3650625e6d103179a0e62707ce330aee2564aae883d10ba444c2d0954305c643bc0eb940d0b020a742958e0ea1df20c44378ef10dde43bc5b94e3392b255749578ef118e938c62d08c8492b3256404e943d191d2e2624684dc92b3557471989592a9e5574373879722ce0dcc1c295532a0a217488990a903ae38c42a7864f1711459eaa7955d12b22174418886f2226459c0eb90a9238231d28b3c9592aba0fd4171883110de470463a85a1234a43be3568b8892b355744c989591c6720c443791c116e5264e36094e692b35574373878303d60fd417189592a8a2c8a4acc1eb07ea4e9400e955d2a9e20f43f6899312b2508c2cd8141267e30f421c91a50d5615324c9d55d2a2a505c0f583f107ea0b8c9d2801d00460a2c67090ef231a38cc1fd951d0942165c723859b219a142c8b392d90cee264c63f4e33aa2a07ac3ef8e3304121652aaec6710cd22e0aaadc5a11465556612a9212aa9f553c7788c5aaaaf0fac1e75555820a1462aa9d3cb178954163389504aaa312643dc871a8ef70cec3bd54e1820a0cfc3c242538d9a094a8a9d15329c1553e338866916cd55363f9884aaa971b4429a85ab27321bbaa0bc02d282d552605a8220a6bf09949af550b86ea542a567c29b159d551e0eb821aa6a34d4437751678ca6459c3785545853a0d8c19155438b420fd40eb91a52a831aac2c0454f8b42153a5c4c29d17112dae2d08b6aaa7f44c4a9dd121268528a62d085a31451194e2e586529347268c8d25537841616524acc1eb12b21652a73c1eb12d6165ca9494c0a9c73bc462a54db8f062082a4bc4370ba94feea4b93faa9ab0ae430b54b1834e06b410d53eb8a12484425d53e383d64faa5acc1eb290d25264a48b58a1af108c2314d2ba1ae34aa847c01d005a423a9afc21b043a01440b252dd8d964b7298cc0eb0a514c5612a89e4831f04e40c752f1a62a15fa96dc25529621b9a92cc507096d46de31d8c6aa2df444c2c0512984aa5062847c165284541be219851522521752737c3ad07dd32dea6085968fbf0fd498c83f08cfb1b3c60c4533838e4bc204ed4e70a660272326c83110de1baa2a7c83110de1bc2299c1eb29b6423c3608597136e14c628384b485f705249fb409da9ce02748db82fb2372211c42e909b100614c485481d7211e0e148d3864c8a632204423880f18a2538c2d0935e85f739bc8dc916e813b539c04e906f1e490276a73809d05f614c4a6a8f248a630e14363864125b6075c92c42fb9cde4dd43639462813b0beca738e6f27c654dc8dc88470dce21743ef87ef101e1e5c4118cb718422ef46448989131a2dec62284330a2a))) (q (ReplayFast.packedGroup 6 0x1af40f485930d7e15b489e85b7048204fc7f6815107b523767a288dc99fb1af467e85910b2612d410981e501da13f4201951299fb166c7a085310b2e1a84a1b81d70d3e33f27a0c50b08b933f63be809b1e3e46e467e8f43236655fc7a04cfd99fa4bbc5734b3d8b462cf27acd08f1eb2014c9478f33004a49f415285df0c02014c152827b005a02bc3be869f26bd5256ada8b68a6bf137497384bb01da03ac273850906e2100c0fe949526bd4cf6369933ca92b06542b6903b1f9e3e248169043206657046a753c38ac24f0a847cf5900a6009493e877d017e036406b8109021641f49e482a5005a07f4a11908f0ada3fb41e981a707362d6a7accf59251e181c30280b50bbe3ccc93e869f29295436ad683daa92b1adc35f84dd252a03b407590db059e100caa18e9d87a615b474e4f59804a525493e8025251e181430385df0d3e3d64a86824708161ec43d9884f238e46e4418550da0fa02fc02895672a46086a7acd5832a1a091c184856d288e40fc7ac958eab075434a89556781b203a405f801b00a207f410d55138ada500aa86c3090b3650dc2b68f58a92b0d740858371069603b407485b50ada0acca1dd03f27fb1684acc528f8bb618149478600900320043c08320a51f47948fdc6930cc5448689091bea36f50bc5fd5051a7fa3e3a7ccc5db2652199c13e8fe29e670094a764e51894a13725adcf891f9e353c78c876b1d051e5625893288a871a7c26e40258a86176c2ef8025016602e40498795120e00cc49b804912764c7c49247e9a1b600cc29480e51ac91e5605c85430bb6009425c86bd24fa1df42f687950bfe0cbc3f4856d2b42407c7f0905920ea35cc834907f07b610542788ee701fa065495b94a52b4613145ad47e9a53251743534795804a150c2ed85df0d6e1afc93e86070f2a1a8419847958166024c9ed830b278e0d44019856d2a860f4c7f645438c0a0cb4a7386010542009405980b924fa024c3f4879508be150a3cac28f0f2a24ec01989078a8207a44ce85310b2d1e5678f859b133a15040198049228a241a2a1c28f0172394429585430f2a46dc8e388571892428a728c0b90d8639443498f991e6646dc3ca4f338db250ea728c6dd0ada471c78f88570f6e102c123869f2a191fa6302832d29ce0a841478025016602e493e86c10efa024c3f4856d133a52540198f69026204ec09b83d303a2559a4cec5910b2612d40f490da8fd30dcc3ca94e90db250ec630454da68647ec99e40258bba181419694e7051e00bc05c927d004a107c21095c72b8646dc35991c7109a215c3f587b71e3e118462980eb0a9607f40a084ab933a102a012d27d0bba1814147832d065e1804a738f33082200940568093251e14fc34f86c308521a4c36284ab0dba15342b686b32a263e643f48213042a07942c68e5101de0ce482883772b5d414609190571f72420483390771fbe3cbc023808f04f2018427c8105049245c23f4c5930b3616dc11b821b0282152c82887e8aa2715b478f859b0b26084ca86c59b274e16eca0183b120294a3e0178031015a02e43be950d251e109434991b70b5e15b435991c7109a215c3f587b71e3e314c2a58141080213ec2058247043607f407482392b060b3ca89528f805e00c421484b701da03ac27384fd059e100c0fe935f032a46dc78f856d18a64a3c200903b1a9e3f3c7c490332b83041430892b6aa1b02e4a86852b0f29543605c8429096e142427e950ca36f0ddcad79574a0f7168c5e94795a9d20e4c3c687950f2e426c3f786e720f6564cab291c10c92320283dc6f12b8215246294f338bba181419694e70c020a3c05c927d0d820dccae4869f0d2654342a6c0b90a9a164c2b681d7042653a41c9878d2136571479986f10b7641ea2a6c59b0b1a3c7c1c9878d0f2a1e3c84d87ef0f62102c37782470d561b3c10d91b7184a313c0a084330a995436973848d0ada53a47cc83930f1a444ca64950cab930dcc36084292b86571e9388590ab87570cae381d72b92091c10d814129d2564c8df9565223a1e5432487ef18da4fdc64455c9a88e557cac953fda7fa1ec2ae3d4e92b8b46ccac955c1aafe57048df55c388020e4cae0c78d21365602adfc55502aa079c09f821b035e521aadec92d25ba24c2462c0491a4e2312addce7d1a7e3f1c7c0876b1e1d56e63088b20848b078c1fd8259030e0912adbcaf70a2a2c0aadacbe918da56ce1739564ab631b6c7b486c29e832f3c7a08bdcab5f168c5f955918ce60c9a67ec3632b2233f45e755919f1e1e841f14f418ce65642693cd2719fe3d0479b55a7852a567e1b183209eb33f3c7ac830f1f5d55b614a91bea9370f2c09c86c299fb0a5467e507d81b2035c2014f45809224cc8aa89369e870a5459182e715cd33f67a28f4308d633f2836d06d293641f2aa1d56d079e0f6c09a94b09fc7199c34483029ed30e1cad34edb80ce0394aa14e9d87fe3fb26bacf691fc635d476d8e9d007603f416e9176a86f50dc78f8b830cee2e02a1bc39f17062d745c086f123721744367959f286d56b61e995ab830a0732ad4c6932651563e2d08b7a9a4f563c69355a7871200ca6b2c6910d4d0bae11482ea99a7334c2b08d64ab4b0d5c16755a38b423082ad0c5af0b2e07942db850f0a021a9aa6bc05f29ad567e43a880f213616f4260885cab3b0954acd5567aace) (q (ReplayFast.packedGroup 6 0x88434981d7048e198c1718dd1273a2f3c5ee81db8ce614540ed4dd1a73a2d126e4c5db167a009434f86930cc64ca418089b71b924e0c3024dc9812e24ec0ff821f044232b40f381eb006612ccab781950c0a013c2b68eda9b7f51643534c498b6a32b45bbc24307e12cf69b4809d16ee46dc0128c4926d202745bb8607051e471c426878f1e3e46fc59e4c498ada3f846f7831906223d9c7e78fba988f14746234ae18c0a15b42ef8309062b2b847d28dd1062a3d1a5bbd3b718912b86570830f06323722570cdbf06223cfa393d1c710ae1edc425909b228e3e3c39385a115c12d6e8e3884b21363c7c2d08b7716b64ee2624cc4926d2027417580251e3e166c2c886bd238e215c3db8605051e318ca014c49a6d202741758025136e427c04e853101da03ac201918d09fa436c1478c4928073dc41104c49a38e312442b50dba38e215c3db86050bbe436c631822102ae15d4a015443843a478410f5369a6d24a1a9dbc02514394e0e02a91e2a6d3471c42b87b70bb6009434986630c0a478c02a8c6304414d7e25a93198bba1802965c02528e54a8635284e0a51f166c78f51b786ba0aca8c6c1e92a6d427e4db84b486e303b41b842eb8c760baa7f6c57507b23fb2847c0d7263141be11c818c9faf100449d46fd81d21bf21b8c0db06e13ab60218eac9f9f09f41844fb99bbe40547fc93af0996303a7d7c239026a062a78cc02d25953b6eaa98ded1ae2415c6b790769cd731d48c68c80941312e42ee860485d7427c17587e9141137de2ed860494132fec5048c88997703b41814a0b9416385c65d819b1bed33f608f817a99ef176c33186670d0e333e4db84b29417282c667819d1cd5282e0cb819919ed1fa68dc82eb0b4255d48d286ad0d9e4f5464844ab86a20c2a175cb5d16f62da4ac787e8804b0bac0128cfd0166024c25591e50542537c360853921260fd4024893b03ae56f2462c3cb25420f1a175c02509560bac36094de89571df404986050c0e1af42ee85df0ab205640ae81550d420f6c019806711890bae012809300a60bac1508d75095608542ac853d2126038c0fe45338bb6539a255c02505d60a84029809309560ffc505857302b214cc2ac8edb2125282e2a9855b21260564a2144ab80a6024c78c893b0783424ca6f42eba3ca014c01282a5005a177c13d86010d2635d4175866307810bae3be8213042a07f42ac855b047608e435c857305d6072a1e0c02500a60a946ba85df0c020a3c1e0907d017e12ac93e88dd111a1684377869f10de13743c787fd091a3f5450544aba38e215c3db84ab1ee2156a1e0cf191aea16bc1e085730a664ff47f74f19a38e215c3db83c1095715cc0ac84aa8783156c0ac83c09aeb14e4a6f4a0ba37e46da504c37727a922365bd8bfb2b663222175c2eb07a51fa68378b50804b009467e87e9111a15b450447918f220e4a504ccfd0fd21a4c350869f0426085c186927d0efa28247fc8d3f202a4ebc7e390211d92016c01e80ff09de0cfc0468a0b1ea20b743c28af70b523c7a505c2171c6a084c7648121011a016c059809305420cb41fa83f317ca3eac1c6838526d24cac8af80e5032a3e04019807504e610449c14a09a9e602cc3be809307b60f4ca58819507360e141fa832d05ea18146ba86bd0bba04fc0198937009224ca3f4d4f3016602b405c927d0126180430386bf0bba177c196832f07ea079c3f4488d8d3e009467e94f324fa3c6430286bf0bba177c2b680b30efa024c446893b0066079c1fa832b27b628249d78d2715ed28261ed81512a19223605980b9061a1df40498faf1ff234fc7879015275e016c07d888d042a0fd476486a10d264f6c04682251f8e4084693833f09de1e12446cf0f1a7e07544468e35006606744838a071412282c25f94c49f5f1df404983db07a63ebc0a08151006622ec7eb4fafab5607347c4c06500653c660128cfd24fa15b478c4f458dde44c4abb49338cee24ca78cc32d01721df47a28f191ff234fc7879015275e075471a819d140e283c7acc4c91e493d16197832d0efa08547a283f5238e0e141e98d691a7e4ebc7e38f8105b62bda7a2c84d0f1e0cb41478141042a0fd41b983969e6734fc7e382db1f013c661ed83d3039a0e141d783ee99fb4a3c04e4b798cea198a5adcb790cee2dda46ec6d1276d1ece37393dd0f2e46fcabf4727a38e215c3db8409061e443a1adc3c705d706d41e7428186aa0b3a012d28f1eb23ccc012927d19fa014c15285df0c020bac25e80af0a86136c25086a125ce014c152827b04fe479414788dd0efa2d6c14086b90b1e15b43be835b1e821c9c1238217046a4cac0ca840b0f6641dc7ef90671ae2415c7ce908109de57023d9c7b10f661e3c42791c7237e56ba393c56d1e3241dc7ef8fb920ce415c79790811dae13bc082833f011e018423382250e4d3d061ac86909e33086c0a08f1914ae325c59e4f1998ca168c640915518fd0f061ed8fec86b73fb41ed83d329620f3a140c27b0efa024c140859304260794077869306b61b741d883c1073615b4add4b5b84f61624140856d0dba16dc89e839b046e09045ad42eb80a60a9413d91e5017e035c06d8109021641f4a2c84b508ba15b42db903f208613ec78c8fcf20663ebc7c482eb207133f693e8025251e23747ac8f330126181430385df19fa02d42a184a10066) (ReplayFast.packedGroup 6 0x9940f18235043e0fc4098939285f70ca45f283c28417069c1ed82eb004a082c7a182a1138255bc17d83330f2a249618580d928011e561758025034e0f6c1058f43138255bc17d85db0c0200941758f43051e0ccc1718d1905462704ab793ed05421a4c99489250f2a00cc914918c924b2704259802f2726087c42fc23103f90bee17582a3010a0c3401281ff06524f5c350869b0a664d7c42f420b834e0f6c175830d004a07fca79895d05460a84042820b06664f6c17889c1124a0bec0f5821f272600bc48342fb9f760bea4e0c221043a04bc9c94925aade46746b242fb8aea0f6c34f82fb1f71082e1518085061a0ca49eb86a10d36217c105850726bd217e2ba885e85f715d41ed91c7109a1fac8078ddf1e663fe4263957915fa0bec57c485f9f56403c7c08ddf1a7e40841a082730c9e49aa0d3c02505d6069c49d89c1124a3d0c5f582a10546217c1998097061603b427184e50d3e18042ee9295006607a40a8821e97d7176c69149c1834e0654175830d004a07fc42f8333066e4f6c13e8dd10ada379c81c89c117d540e614781d705d615b41799523205a46ccabf4dd185d6009442f833327b6069c0ca830d0ada379c0f583eb0b5e50ea42fc19505d60c3401281ff10be4c6a68fc2a105461a8430086bf0bba1bc468f41a7832a0bac1868025034e24947a182a305423744199809727b6138c27284fd0ada379c69185dd0bb64a549e3930c9f1355ec3538c470cba48626e8d2cb034d24c628e9430924b0654175830d004a53cc2b68f8905460a844928333012e4f6c6f38dd11261379e0ff821f043a510c86f8f332af124c60eb81eb03ce16bc019820d009224b48a98930924b1a944928de72af53e2617589370c0d379e1058cad288524de34f94b4834f0bac01281a71e860a8c150856d126e4a1c5f5833306da4f5c49283d328860254a9186010d7e1adc2ee95431f120f3a5f5d3ab061603640768353207124de01282eb034e3d0c150819503fe24dc4e086a1066527062b6830b01b20d4434f8de6926f15b401282eb034e3d0c2ff82a105460a3c0ca830d29ce0bcc34f82e3012e4f6c9d58693126e377c7c08fc700be0cf44e04937a65212342b6819503fe510c0eb952317d61e540f4803300c624da5f5d1c7109a1ff43d1885507c653a4359858517d62f843fc8bcaa07314a435341a7832a0bac18680250ada257415181a71bbe24941998fc727b63e0402f833d203e270607b81ff0d3e1a4c80a8ff9204213bc02184cb1ade45f469f956b04923c3a492c6a1203d069e175802512ba065418683d328860e140f3909f06664f6c1f581a70c021adc2ee83cf00ca27020d3c02505d6510c186819529e615b44ae82a3054202540f58fbb0b5e427c19983eb27b60bc41e9838503fe17fc34f8693124a3e940d3846101b6379e90b8937a05a379c81d8d6f1a9d069e21485110d72541c1e781a7044124960248937207224c42478924a13f07fc42fc6a10d4a42fc30085dd08be217a828c407080a08d410e4fd78bbe1812499c0491fae24cc49b4d1fa7ce00cc0f38d1e9f7749641054fa58066079ca374f43866a0cdc302836d0bbe176c18549c1870a1bc44e083850de20cd430282f527b61af435b8f430066079c7b3c15124353d0e1c2815700ae070c0d8955704313cfe7b38d7305b23e7a76dc335066e0db41854df38b4646ea6e8c5dd1a45372611a87de997753d48df432385ce0c8a659cdf319d6523c6594b5b86ee0f8252bc2e32a2d0a6614c91be8f670a548284727861e102235ac53b0ab10bae93e82ea89a319cc3368bda862b1a1433142eb85d6009452b831509c613944db86b525be14e491b431594ae0274175872709a246e43d985390ab205040ac8b5b062a50443d84b5b95ce4b6c50247b3a37232ec6028ae717ba2fec14a848f0f651c9e52b809d05d635d43938b5a99ef0a3c8df4ccf8d5a1bba65dc31516f320c43d843159f1e0ddc18a4b3d861e49a2393d1c7109a1e3c78f8b3d0e4e46fa59eca1d15c316845ea4a57804a176c69193690bb60bac012860514ae176c302860103fe1a7c34986632652478c0ae84d7009e087c110855b199e32b41f5956f038e3f940ca93fd202e35046b78de094af35d47cc8cf7199e09f465d4a1d8ce63c92446c23520fa09923f4c2e316f11bc604a809707e90bae93e86f105d62cf450e809d004a134430384e3051e12343d946f185d62cf450e809d004a18ec27184e5091a1a8c26887b3051e1bc23d9c7b30cda217441e88232206399c8df8c028f672c8c8288c048de3027457044d1968a2b545c08b830d9e174433b86ed10de21c443b878f104e1edc8df93f10c2d0c5657393d516450bae59e8a1d237220f4881883110de49f404e831505d64cdc303828f09a216442cd86f1237e564a268c7e911190bae18a8b3d143a46e493e809d05d6134429586bd0c0a0a3c3d9949489a3295c8dc885d236220c4437809d0b22165c2cd81d70de2564c1f18f4323650c5650e8b3d2372027484f80ed01d6100c18a828f09a215b481644d1a7fe55fa18acb3d143a46e424684d1004a427c076809d06e20c1c18a44d196d22d745a8843309a1295e52b9436943b287494344d18a2a465c2684a1d804a28746e443158ada0c526e4c5db1b9237dc02a91e323f537266e485db167a00946fb828f043e)))) (q (q (ReplayFast.packedGroup 6 0x45f6a1483f4862b178418a4ea3a4163a8c8be52a3825e04cc2c952518d0a4aea905c20722f947b625284288deb13e437a519781e601da752c3530615385e27f84609b6f3d547e582d71f091bae2d0909b222655043754da99b5208141008db69b5336a41038ea49bff37fc6c74e039b2a380c1018e16a31f37f41018e109bff384c1018dfea2fb36d41008da69d4708147514e1d809e38726e2c2db1b8939d601d8e74a2930b4c16783b522a144be016815ea217049c0bd5105aae2057a873c12703b941be9e98302a06b08ec1f592a89caf0a0c31082ce9c97395c2b08e4a9f1715dc0fb4e7585ba01ca736c41909e21142711c03700e9369611e81f4832309040c847c3811e02346d247258f861c9270cc1132545381e02786010555371e1198264951b1684546434f85060d3c1664d5d9b8e013c06c91729aa34cac119821a9a3b04d48374cf9809a439a668c10f04c9332e282841f08c521b6006801310d9328e65193d70c09331627d84ef0b790e9602e805f074914de39f86fb0a6e33f21e6c141192d0bbe1e686a905dd262e07e878900ed25e62ce85be92cf13a428c49638d9219dc37549558d7a164c2cb84270a6124ee9ef86ee925b17843184873905221ca48fc4b10b211c2638491c680cb0194a37813500651536369854c9223184480448d3867a357245fcc8f116319bc628489b85fe0bc404e48958462025408b918e8e57016c3954887a2a20b4231ac0390242080407d81dd0c6a01d2142c28508c6435c01883b505a1220e08980630486482a3fdc097069e03ba2b3c4f10832113a145c121044a07720b2c30706060a2c33040e7845e4942072c5db0cc5038e8cb87b0819344cc9f79354809303f403b4017802e4f1402440598bc24bca024c0c9002e471c42b87b7009244b444a4049a38e215c3db8049125a220c034806700ca018c02c81950ad6255445d8145029a3c7c2d485a7081610042048257067e462c8cd87c90e2601d46628ecd1995005e4bc801701ca039c07185b7220a065407180d500ca099467c82551c32066473640178042005c072819502ca057c0a080e701c616dc2b3891f22661f46a5c878c8acf37944c592af225d0d86368910b23810396064889b01ca050499f87d081cb226c06480e701c616dc02480e501c601a40319105110e24ec368856b12c652042b3822704ae1fec1b0839b2a7e52142028f4305ae0cf481a89111aa10d8649d856b12c614b4368888711a647047a1886f10e221dc3f587f70f6e10241b0917d0aca13ac7c447fb80ce018c7c58d1d1c460e6c01c8075028a4f622b3c52d0da201a4033806500c6159c7038cd11cea3a443fa84f90c2203ec3f592b721e51f4695a896281931f448e3884b213647043e891c7109a1fac36380c901ce038c2db80d500ca018c78f896711da25543fd88951416052412f8cc70a9607fc29588b08ff7012449691c710aa203c034806500c6073412391490b891f4606480e701c616dc4bc806500c6168ca488e991caa066444d81cd048e2aea064c14101921f442d18f1f267e258a3e8c0c90282255445d897881931f444b38f1f01ce038c2db949101aa0194064889b1d32066c3fd40c981ce038c2db901d02b2039c07185b7037203223fdc2651e5d1f4607380e30b6e1feca4885390b26019478f87d1117e4bfc1088e991136066c79747d183fe40743e880c981923cba3fdc53901ce038c2db859303ae05042d191ed0ff625e28f6c5390b4622c41bb91ed22094ad62b5893a9f1703940718067080a3e2a488c4eb10c522c6458896b122149ae082840e9cff39fca458d40a4b3198c17192eaa46f123433051978f462d6a8c3c1d923b540060ac9000a2fb04ac08f854aa2a719d41cf51498a2612124b3c5a30b42259a882c5a312f1437e2b5899ea1b70ddc381509f8f1e0ddc7ea8702a0a30e14976503b8cd2206441693570ca60a3c1718330a0731fac8794fbb8c1a18127dcd2f305f242ba7d5c0b909c5194633486508ca719a4329404181ee0102746c0f51d19068e09681a29f1301748c346f9811a1be20d0c05d03412116236803d00e9001e0cd800708d6188c422801100064ad23eec04f22690c7618e87dc863f52ac899431d863a0c7c45347dd906220f43d891030fba103a7a1c5bd269e1bba040c04d01013cce0a591329dcf452488291329bcf4c0436f4dd1828e23ba6b2c34d2765348e12885be9a3f198c73d86389a33024c04c84e297d7025404c859697cb3b9c6b9495da5ce4a6426e493387621b0a05fc107017d1e5635f86b7079118d63a6871087831b1c46e42eb8db618d20fed3e712b9009693e8024834f14e429e81fc804b009417587951e860a3c0d389331a32176c17194e6834f0bac01287951e860a840d389c105460f0257ec2cf0789270699d892582b24fb23cac1a705d61e5449283850de224dc3038601051e0a8c35e85dd12ba15647b8893a92bb424cadf8032926f177c1508602924b1e5417594f3004a24cc3038d1f0c020a8c15083330bba546c7d282f120a11e5617594f31266009417581a70d420ccc19b82a329e6025c17a8795212615cc2a9479582b21564499909285f704cc10f41a7a4fa069a105c6850d160c2a0d3c2eb004a069c10582fb1e862704150880906662fac49242fb85d6009449b895d13820bec1998f890a4a) (q (ReplayFast.packedGroup 6 0x1c068ae83fb2755068611a82431afe374c6cb40238046363c3128d9880470074041846522e60a0c6c28d9b0686023c164827b06aa00b4014860909f2008c22981a12c0e35ea0d0c7cb0c460654aec8d7f044e06840bd810102064e1c6c38d930476147c8fe4023805a581c6bd80230ac2090c6cb41759af615846cb82c906aa090c20240239b0235ec6ca85611b2e09a40148023003a03bc28085071b2636440ba8c932b7a45ca0bac41900c200ec8fb87010f8e05d437b4863abe60a0c6c2827b1b0200c401480232a46363c2b08d970a1e433412188632452579408d56098686366c19d8d872be6218ab03c23f0325573eae78d84ac0b06540bc8d95044e071c6bf56039b120eb46c54e259c4a3652b00c4e9082a1262afec01d059d1d06004800b0e81416e19d830f06d5218e08c8d9320b603c40888c930232364c08a8d7f10c6360c06c96011b1e57f41675601822a35fc0888c930232364c07880db01ae001c2b095ff8b6e365aafec03101b6118a82dc4e909d636446658d8e90c7023c0cd834105b2416c431839b2bf713b427795f99b16365c7448d9aabef06540cd95e1831635ea91cc33b061e48e417441ab8ac2578203bc22f045a08a46bd8d7d1afe06ac03b8c92abeb573484595f38c423662af8c46f1b2957be12185b6a2f336248bc8d80abdb11dc6ca55eb8d2e3662af4c063022203baaf3c1ad1b11480619e83411b0e48046c255e58a0616da94dd39509d613b46c7929b1b2d42e620f90b8aba300f46c643b39b120ecc6bd530f8446089c1128d7b1afa06cc09a818ca53f4c3c94f8d86a61f3654240930f1b11566634b8d9aa53f4a7c9b6c5bb1b2d4a7e94f8227044a35ec6be95991a394c06ade90eaa53f395c030809109d2040c39487d31b2a56f424080871b1a035c06d929f19e1395e19c833b067a0cfc6c28d831cae366a03bd5d500c2361c08282dd007601dc38791752602360c19e826b2b760afc6cd839b0a1e14246cb8d91278208bc116936d1af54c06aea8d87020a0b7401d80770e2e1e2c38787c52b461824af18d9b0a1e14246cb8d910ace15846bd8d95035e574498055e39b0e0b74082833f27b60dac1878d84abc3064c6bd55df88b6036c041488389ee220c6cb55dd88fe021aaedc0ff00ed57666ca81c52baf0f6c6c455d588ce3632915c30f2455574e1aa8d8aaba30ecc6c455a3ab4621022c4c2f9041a141c2c455cf869e57361d68d88ab97434c6c751a9811e46a2ae4c39b2b8f36142038d7cab8b088c11495c3a53a365a9c1c2c310d245d40009382ab830b5c16d8d991b02324cac191931b25560e6cc95bb19263624ac18d94ab7f3654adec1c91b1156ee082834505b611ac37a55b5a3263662ad9c6951b31220e27884eb1b22364c04c8882a2d70004005916aa53708dc28585b6819712f46c585070186032c1118f410806191432e83dd0a32361494d87e2ab5b45e46c555a388263632ad0cd89036a36529b6d36d1af956660d88d88ab1f184420984f908a94cbe9978b5aab070724875557f815a08829b2cf8f26ca3eca6b5cd6b1ab211ac8274d6b88ce11a46b5557993ce55de3398a169d4719bc4f04dfb9d4637eaabac4ed0a3155aeab5814702922952ab5c9e3029626b2a68d4d11a71559e9cd8e3e9c9f559c72784c71b25559e26584bf1b21491e07f924712cd555e08091f8a51713ac9455553823e3e22aa1c4fb10214f8607993e0aa8314643f187d30931259e25f8966aa6f27340a589aaaa4714342314183830604fa8e9d1d30a31374e27d8862925b1a144964dc59eaa3e1416c8d429b6336c41a78314954b0fd411d83ee937f26fc0a48aa4994b374c6e28ca49e073c0c67d551b9c4a1d92a8bc25504a226aa715c5b5291603ba712c1c91c3132fe7158cbf05b63892a89c6730649543629a85648cfb1b4433e54f58cde2d1a248c255092216fa987c1110392021a88ec14b261e4472a73c0df01ba49ec202943ea9ab0a3c8a254c7853a56ca4c3d3df130d52fe36386eca973123c4dc4e038a4252aa1fec3fd1c0552c60a389a49c5b38b489854ab8132024c26f549b8126025c19a54959e0a066c73b541b89e2506a92fd25f237d524614793fe9bff531c6ff527b812e025493d548f8132025c333548b813202542ca944381c203742db5437853631921c7c031005e0e3aa18c52b0ab150a633588309b4b00bc29f85971b4a1642a08c32b06960fd411d80eea807500417a951ea80300cc0f9946ea7e3176c01782f9071a4bcc93783f50a1207cc25953df812e026493753d985f2329c19a810b01794f5e2ef82a10c0921ae435840a82870dec0a1839481c7038c20553d586b2198a9e3c81919ab335435885f8a197163486542ef8cde0bba0bec11f02f909d6135827507254ede2fc93938d620e4a9c1c70f00e54dfe0588336a6d3045419b535781fe21129a7c20d0b214cae334937ea6370a7451b530d82922aa2980c18b005a0b5297fc29b22891b5e36b94d4a5b742342048e5385c6394a2c4c4250b1212ea7bac3c7079608fca4d818c99eb165c67a85909e930bd41fa4f3d85360bba6b2c50f1ac9342e2548e4696ef08f45bb47659e7a1d946854f3d9e7a0b6c16c8f489e7b3cf416e8f74a5971684a5f52b58d96167487d51c38da2470c377520b840e00fc07a80a10ce6233205fc04b017d) (ReplayFast.packedGroup 6 0x363c0f0811d0042009c008834d0eaa1cc407795e9022a04646498d7f1b26066c27593c31f12365c1cd95fc8e6309dc6cd816d1af608ac04684591b1e01740f084e70a12143c28187311b22365c6c987cf08321584aea844e8e5f220c6c5839b0e5e4572441cd870e5e4db46c184591b1e05b46bd8021004e00446c591a909ce13ac44180ef272a324c3b58d7ea353361c0bd82771b3605b46bd822b011a11646c781e1023a00448da85611b2e1dbe28785b68e5f579c13bd36d1b0605b46bd822b011a11646c781e10c2213e413b872f1b0e560c64991a91b151cbe42882779b16457422c8d8f09f24db46c1861102da075c6bd822b011a01740f0811d07360e2409f852b1de61cbc3988f89236a21a48b487cf0ac65704162801304d609dc228876f00e20b82779c4591b1e05b46bd811d0042009c00880f1004603bc6c9850109fa365c7798d90a6db00b46c5835521bb57341664459abbe324c9b6860908b20e6c0b68d7b03c200bc01080272bf6360c6c590dd018608bc113822b02de365c6bf8d7d0a16101c7498d851b0e09cc16d82c122ea1c3cae750dd88b257ec6c18d8b2bbe324c86e936d0c120e6c0f08011080a46a61a583511b0e36140bd82db235157ee22c839b005a57b6ae982ccabbf57b4017801b2bbd437622c839b21ba57ec6c955f989da57e2afece891b15437601784e721b948360108027241a362a923c03d0046491c28c8d91097a51329c3c3eb1b094db6017938688b305b46bd805d03c200bc9b684e70a16141427f8d971b22364c117809100461cc43f3845908be11944b38d8c88b34db42858d9702da35ec273822f09fe364c011811d03c214146c880911b2a3e240ca84590ae54db6017936d08b5012616d8049000a0afaaf9c4751b314376af8845a82db43740b695e79b3656d61ac8d8a82db43740b68d8710a30d2c6c5416d82da360cae990dc82db437406c801b02da0b6cae08c931b1e21446cc558382f6184415d8d812b0656d46c955cf80f6119422d416d805e05b427784f91b26363c9808d9882db017c0bd95e721ba04d46be808d027204dc0f0802f0e5e45a46c580ed06a23614139816d2b9e363aaf3d0dd01da036409a8d7d027204dc0178021004e004411682251b2e35fc6c590cd2bb23a4c1aa8d9b1926361c6c195cf1b1e56ec6c98e571b29573e6cc861b08c556666c8860919954e6eaea86f5192543766c58011080a0ebc6c447d78b2612ea3aac021004e0044078802301de140c6c9462d87e20c2a24dc6290c5a1b0a0f0c1e1067200b4166960303c106060c090dd0acd078619c8021004e00b40088d83067a0d046c38d852b3207848ff830483c3362cacc81e12bde365a0f0cd83068236141a28d9b0cba36443228d8b2b9e0fac6be83dd004248046c980cf023a15ec0f087550fae4e6c24d55cf9b0600446c5834126263612acccd831b160ce40088403068a366c2848d910a1e365c01092011b260d046c28d8b023a0f741f58d7d0af607843aa87d719e23632900c3451b3600442819200a9c308bc11682291af635f46bf81350022579c0c6545980624e1e22f936d9b3211d46ca530f8c9e3612980c47124c54a7e27784f909ea364c6c78d9101322122024c2db00910d5eaec8d7f1b3212041ab936ca3fb0d648aec0110809395e0d791ae86af57646bf929f1b22141c04c801106ae361c08891fd0d2e360c3088d9a86af18241ab93011b020b5c6c48d830392021c04280d92bf90d5eaec8d7f261e457472b86092bb235fc94f8d9109d6008c030806306ae1e146c293871b3618449ed8d82a70f1974a2c43578a0e02642758061002203bc1ab8d830c22366c8668d8a86af00443fd83571b0a366c047830f29c11e16047830f0f0945769808d809c4b11b46c64d4b8c461c54422c8451b19218e6c395991b31008e07f81030045114e2339276834312046cc40118022364c2298d7f1b16090c9b640118022324c7128d88802300446c1805f044636646c58235047e08ec12188631afe35ec6be93871b2e03ec0468d4b0342363c8ae86a31b0e363419e82db007a45ea8aec4fb09e6366c8ae8d908343362c11d8d7d011a090c6cb823f1af6218c6cc80111b06088c27b856129ae06826a5c46508e236346c7803d1a960e728aec41f19d9218e11a823f1afe066c6bd47019b2e13dc6c784f31b2257c4869417b820203f4011cd7f2bb2324a008d6070022580cae74011a2ba35ec6ca8c93002203ec0cd80231b3657cc13d8d81007601cc387873b1b16088c11d8863270e05ea011cc93033603ec00882232b7a008cb058001000600ec7c48d81067e0d0c6c58d870e023612b05d60d002203ec01191771afa08ec6c555cf81ae03a4166801d2b9d0046b0180d701d20b3400e8011032a45ccb068c92802303a4166801d01ae0044ae7d5bf22e506863518d86802303a4008960305a50046b058d990c42366c3128d8f09f2324c0bf80112c1d05fe1e98d888023363c2b08d9b0c12088c1cd817f0e8a1f3c0d0845500de00340088f890686573c6c555f381d257cc167560f9b2e090c6c5560da2ba066cb05cd7b2c0f08fc6c555bd89f213bc27a8d8f1b2636448fbc46f21a545766bf8453846a362a0d0c56108a5008e33a839b01ae03a4166834f05a609ec6c28d81011e0d0c6c581a10046324a6e9c39b0599))) (q (q (ReplayFast.packedGroup 6 0x5dc0c9818d073606549c141ab8c22062a0bbc0671b2605dc0c5d5b31b3504f627b813c82ef0d340118d831af6019c6c9833d02f6004427c8f2b0ac2570a09ec0211b2d019e0118d8300ee324c1a68d992b761a4c6cd4023aba6019c1a68077192600440118d93232236440bb8d8f068e04f20bbc0231b26019c00884ff01de00ac6cc862508e24a6209ec0231b26019c008848d027a365c28087fb01de3614ad98d9b0c9e56cc33288d0827b008c6c9834d00260044ad98d951b3604f40f08229045e35fc6bd81af031504f619f841909e202440bd80771926016c009801123361f2409e88610356115209ec33f02f601dc649805b259e1c3c00980110c124f246c08e75032a46bc6bf81772bed008e6cc834d00ee324c09e8d8f004618241d9844f068f0b741a3444f80ee324cae88356876701dc649870f0f8a568a011c13d1b1e0d341ae8077192600449e48d8100760b741ab87170f16578c167802324810d361a68d8686af11acaed434d8d4236621a3cd812b5a3622162d151059d06ae1d981aa858700442dd95fe855f11e4312936f08c109de284834d2bd109ae2758467248501deadf95d680470d746cd850f1b2e018401184e704f60a0c6c08d8506761e14076801100ee078611783b283433654af9927082ef066c1d9416d8692437209ec62528b20b3a065c33726d501c611493c080931c04010c01109ce16da009c4591b1e09dc6be801309ee13c46cb8cad1b21004e13b8d7d02da35ec0f0811d0042009c008813d1b2e01c40bb826b1b3621b428780ef0026364c9ca9221022635fc6c38c930336337a009c013034235fa009c2af02ee09ac6cd886d027a365c398807126da360c22c8d8f02da35ec02e81e10042009caec8d652baa324c6c3925300261f343e791690e3201240b7807a802711646c7936d1b065754013802104d6366c09e8d971aca361c15795d91926234c304816d1af6078402e807102ee1cc443692530a1e09dc6be802f0ace113c6c880130b1a032c25942af84d6366c9b68d83027a365c0108027034235fcaec8d6519260b6c6c341a182ee09ac6cd886d027a365c398807108b2363c0b68d7b03c2047400d8227000e462c0d08c9284d704f46cb81770e6201c413b8d7d08b2363c0b68d7b03c2047400d8021004e00441358d872442364c1578d7f044e001c64995e90222141c8b98d91032a02448c542af855e05dc09e8d97004209dc6be826b1b0e48846c9807126da360c0f084591b1e184401395d927665754649850706e23b3416c8d910f9a36044038329261e1a0a157c177027a365c01082771afa09ac6c392211b2611646c7936d1b061844398807102da35ec0f0872f044e35fcaec939a84d711646c7936d1b06184409e8d9702ee1cc4038816d1af6078401080272b821cbc1138d7f2bb24b0c64995bb1b2505de038936d1b0611646c795b51b3618446c5834b06a2361c6c295c121f21db43e7958f1b1901c609e8d9700e2008c0bd8d93241a361a038c4591b1e05b46bd936d1b0604f46cb82771afa0474010802700e2089c0bb8d7f2bb2214464987551b363644308841904d64b0c6c995bb1082361c3e593b30c4655bcb028d8884d703b49144071a6da360c22c8d8f1b1601c41a5835106b2361c6c28d9b011e09cc30895c128d901c6038839b22ba362a038cd8b08b2363c6ca813d1b2e00840138011055e0b0c6cd886d2bca214486680711b2657ac1ab811a80e305b46bd81e1023a3e240ca805d23361d9c3e4936d1b0611646c78869058a004c1358d9908a2360403890eb19250b0e157936d1b0604f46cb82771afa11646c7816d1af601740f0811d00421844161919b1f1221a43e48767032a57041628d87002609ac91084511b02364c23590ed19250b0e09e8d9704ee35f40108027002202446c885070b1a438c07742af827a365c13b8d7d002203b41578091296e3642157c2af1b0e03649b68d8302da35ec02e81e1023a006c8cd8f890ece06541618d9b06a636148b282db22e6324a161c4591b1e078430895c105850abe9b68d8308b2363c0b68d7b00ba07841a683471b363614308808f055e34c2428c50f24511d5628390ca8e630084013801101e2008c07785011b2504f601687311b06362c1aa8dd30e62360c6c5835502da35ec11784591b1e158413b8d7d027a04ec0f0811d005a039c3a287cf0eaa46d40478091001a36146c8845507d618247d882d50cbe0efc3614755805a3bcc3a0c609059d1cc639888831b151cc63988d8708b2363c3aa8d9b0c2221440b68d7b045e15840f0811d1de61d048da48838e62361c42880111ec11d563988d87069a1d54436c2771afa00bc016808f012236144368d908eab1cc46c3834d0eaa05b46bd822f08b2363c2b081e1023a46d41cd91fd1b151cc60b68d7b045e11646c7856103c2047400d817b0e62324c8d48d9b1106462c0d0c1951b2a06840424883805a023c0488d851b22220c32e8ea4a35305ec0b68d7b045e11646c7856103c23cae30895c10e5d220e13b8d7d07d6362a398c17b02da35ec11784591b1e158413b8d7d03c200bc01682db0e5e18446cd8731011e02446c28d9106a621b6284865d061607cc25d473182da35ec0f0822f1b1211646c78561023a462c79591b48e5f4b4c436845484ef1cbc13b8d9b02da35ec115808d08b2) (ReplayFast.packedGroup 6 0x5054331485180f61af4999484590ee1bba420c5391799204615391e705551fee9178666800f13ac0034635833a18d23e6c539095233d42ac40778bb601ec6fb943504fa014c19680768f1707d40fd823d0b211e166ce8e868eeb1dd43c28afe8847108c22d4785960e1dd42198af08eeb344c583476d899613ac4324767937e052c0a38a228e8719046af47418c82180a398c4fd09651cbe25f84c523750d5e1ab84eb29391cae10e805104351c8602a8053043d1c5e048941a8e03016c16d833d22f513e690c8f4107dd126e09781f688e3042422cc0510179113e211845e87a331143398b7a877300c4181830906a632a21d9c5e900f50dae1b583b319d20b6477643b385ba0b5c673436b9dc2339416d8ede86cb010c07a82030e420772042c04f01090d365b885f6859b0be419a42c386ee46aa160c66f0cd2310a15fc2bf1dd63dac2dd8f64857f0afc16082d91dee16ec7d042c199f616ec6bb42bfa8f63e6a135d251062a42f4a3840598d0a01620d5c68924e9068697885bd0d5643da0c5c02f003e057a0bfc149028e2a820bdc0990a0e4ec20bbc5a318e105d635c86c1079105bead2866282db35ac2368d60827b34741e4411b870a033a06ad41d0049033e4b5943d16ee5302066c2f90ccd032e1d8840480f712a433340778176036408690fd060901368498558809313742718023821a02ea010c0b509c5004e35f86b7078d00461ac93b480170134949400589464aea001c003073605fa001c077000a000c010800b1b0e046c19f818a801700446c18003019a35ec0108d8b00163614b048d8104f605b2005cd8b0022360c00580cd1af601dc64980051afe066c01080f100260a0c0118d7d22ee00d401d8d8106520a92011d3bd2afe4daa008c0051afe008400180d52402364c06d82c28017000c0058d83067a0d14431400b9b16000c067800a800b000c01081151b0e362c19d8d85067e366c19e95f51b05000e01080032536000c03b80050042012408d4005800a000c01080d90022046494f95f91b250016001813d1b1e008406d839b2c06360c00284ef09d2366c6c8841f24ba3662002c0cd1af6008403b8c931b264e5408c8d7f0ed6361a001cd8b000a360c001800bab9a03346bd802101e2036403b8c93059a0b4c8af8d8105ba361c6cc8119022a18946c98d7f1b1e05d40034003800a360c6c58003032a36241d683d0800703346bd800306ca000c03d87170f161c3c3e280cd1af608ac6be8d8b000a360c005834d1b0e008c1dc816f1b1e05dc6c0817b1b0a0a0c065417b804203c482d417780424e5406c827b1b1a1d04135416f819a35ec1178d97045635f40d092c50935008e010800300f61c3c3ba80cd1af608ac6be8d8b000a360c005834d1b0e036400884071b0a45e413692388007362c0028d83001603346bd802101e201dc649805b22f6000c01d8f891b020e6c0bb400b819a35ec01080f101b201dc6498011011e02340638001001236146be807307d61c3c39d926502f1001601180cd1af6008403b8c93000a066c6bf939500161c3c0d5400b9b1601dc64980cd1af60014011802101e2016c8ba800b102205bc11591651afa36141f5907c8017023c046800b1b0a35f443f82be800b0dac6c380231b1603346bd802101b201dc649801107660014115822f044e35f46cb8d7f272a01ec387871922ea1f9c0bd8d8f2b76366c744839b080645949c3417b804203346bd82271afe4e541178d97045635f40118077192605ec9238d8c82f700840668d7b044e35fc9ca80771c4a324a03dc021019a35ec1138d7f02f64e52002c36b1b0e008c0668d7b004203c406d80771926016c408919b22f6535c3878767000a01ec1608465089618242308d8e876703346bd802101e201dc649808f011a031c6c28d7d10fe1d0a1b5c0231b1603346bd802101e201dc64981151afe089c3a1839b069a023c04695c6869b03346bd8021022a35fc11380f100ee324c02d95d122f5008e6c580cd1af6008407880771926016c16d8d87023204546c98d7f0336089c01188110e1e0d32011c0cd1af6008408a8d7f044e01dc649819b011e0234ae48022869b00840bdc0f100ee2114649417784f657b2034c0d90599019e0bc916d1ce9008e01081191b2603346bd80f100ee324c0048d4b02f100860338d8f0042008c28594e11b2d008e0338d8f00ee324c1a680231b060b6c6c5801100d24e2c6c2833d02f605dc387871722ea1e2c87c836b245618241868d8122ae118a0bbc1771b2601dc649834d0046360c16d81ab83563632010c1771b2600840338d8f069a008c6c1833d00ee324c16d817b1b1a00f4236872b22d60244acc41ab807a11b4aed4177ab6606ac0338d8f076605da1b2c2271afd05de0bb8d911b36019c6c784ff002201a46c5938b1b0a193c0118d8300420d3419e807719260b6c1b290f88767182470b41ab80ce57c46c7417780ce363c665802302ee3e8c6ca417780ce572a010cd9500ce363c03480112b7a366c0108d9709da13cc6c98d9108de464434592e6819b004c00881aa80cf004c0088067019a05dc0d5d5a1031905be1cd8013002206540b795e080cf019c6c981ab1b2a004c00895c51afe07846bd822f1b2e0d1e280922883c306bc0c641ab8046360c0338d9303560d3419e807719260b6c0bd80130022)) (q (ReplayFast.packedGroup 6 0x2b48d4520d980e052c5445139a272171217dc2f501720bec21284e285f7005c7d2803307d60bea900c0171c8625ac17a8d9e90bf217c110406781fa019a8f9c3eb03f145d62b091749db7005c05c83351f6e0db41b79361043e01a428e957b0946141c25091f3041a3b6a8f9c02d05ea217a8b3c2c922cd45e6209843ea04340147c086112041431e337883ca0df19ac9fc504d88d23c8a40ac52d1029410e781820719493f862bb84b29cc302440468e608e4f1c9c8464fb781720cda061c0c300e93d5e7a686111ead3cc6a5e86bd264d346e16e8d1a9d071b046cf8e1586020fd2703c2f9265a0fcc35f8385048648249794dbb8a72425a1f6c6c307da41ba6d6c5a3279d367628e85251c5535761bb878f237e20fc14785c70c052646261883a8ca3264432842af855e08141018e14855f000c1008dba80d302548264063809e09ec031808301b24f2403482af1ab9189e82c906908ce41e2034c04f04f6018c04180d92792189c0278063010603649e4827b00d248340278063010603649e4827b23e5328604580911b59219e63d933f18cd18a60ec954a850b089c95c406380c605ac13d804f1b3a35a4167828101b245cc14292a703924802142c27b1b3a56949ed8d69009e0b3c06c9173055603940ca80ed07360a04650806302d645e490090c71c0e1774142904309060b3c19c80ed01d24f6c29091a30b6e3edc7f0907f1e6241a42b084fb0202219a0c0c5610301018e13d862922f23a0c6ae827b009e018c6b482cf030a0aac06f93091c0d48063ca8e069b3b45e46ce4e83a2f209ec741847d1aba09ec90d4e83a2f209ec6ae827b05023a0a8bcc6412401155e77285569d2b1b0c6cfc5410a7e00ca6cec27b1abb013c15585d91c0d1e166ce87851d2a367a314c04f22e603649e4827b0c52189e31086271c0d18a66ae82af0c5135766ae804f22e603649e4827b22f13a562658e94a2f345e41554629809e45cc06c93c904f618a4703521b99425694353520d84f634841554fb7811e02447db5201809e48728fec0cd0a124bca8eac053055547261268a869aef036c06b85b699a7334c6bb51ab8bd20bdc33151a985f20cca8cbc14b195d45e631e8d20a2ef150409f517588a64b1c955516d8b920a6c2fc509da12a4274a84516b841a4c0a034c069010545a681389111f0945961a893d4a2bb0ffc9f387de92673da449951518d7a19828a5c03901f606740395135811e0cec8cd4fb18c823ec21a6c2f901c90a5e3388363052e0d32895c6bb0d7e18c288dc0b925bd445688a8c4b0ce62dfa88ac6710cde2d72647d55d16fe19b4647510b85ba103a87cc4a9257543de2118638a1db154c35e8604a1c30a3c3c850dd8712486a865c6cf0b421bba43fc87f081542969f793f6a13f043c90b48379ea23f1c16b8f808b3f0df484a90ff27ca213442b8197023e1e8c3db908d237a1024047833b106e167c66f4ccf8a1212ca3c4c80510061eac43a8cce82cf059c0e64105867a04149ab82db0f113ec67d88600a0b719bc4344167805e007c0b35049816e13827d8d3091f470a8c3034fa182ea0d546aa4a1f94c6052c5c3417f82fe052c50f4f9b822657727b5cf6b028e4c327b5ca270296270a7b2c80f1a453aee8ea8b5a999f333c1f04eb18d7e2342750c2512831397692894710629336675d8ea11d6239743b58cd890d709444354f61a69a29e27a2cae30cd22b924fdc9fb14f605244d849fb8296051c4fd45c1829617027a1ca8502962f9a7a0c5f318c93cae14791b29def1b3c65d45c184a24f32266c20f099a1702779d07320ee37b46b884c327c104ee09d81fa9ddb1b2c29a859d0dbe55342b24eeb8a6a16742b24ee582a6056c01946e98cde1ba2674c11719d12dc63678b708c6b089431a4ee18da23b926d2c4a51b490c8e33683229dbf08dc1324ecd89de5552483c02d120d395e27894ac88a713ac229400b837e002a13bc09904ed33e61198e5683c308cc0f041a5834a33e2711c0f31c453a9601b919686970d2cab4428b84020a2a238c21708e11f0e04587c28fbb018c3ee4c498a0e3122744d1471e893a1e33493fa9a5719bc6954e758d96359a483c01b120d37d63388df49c4b0e1ca8142098c8a08226e9c0ab24cd366e2108558982b168c60a4d9980aa44d26cbc22b221536562c690d09ad70d4c32e92e89aab1ae46aa416d9ad605b48244d93a952400a6c8c6b70d7e113a440c15d02aa33ca169c35505a51cbe423888110061cbc2bf481190220cda6c7c159226e00926c6c5bd0afe362e2898b889b131af498b4d878b463d0a6c2d3190c021af42ef855926165222444c3ed11124f9a676c47519d90d860b983609b07472484c4d81846e43821b0c37d06c135fe29c90009afb09447164d7b85920a326b0c37d2235352e368840929061bba698c1d91c65344e0a095468daf172436b4ce98a0600420b6c16d20c1339e3f5935485ab0b5484583ee99cb452c426909f1095324ea4a8d3696e3174433b8616864f027c8528326960f19cc4184af18bb64c5c0124777811e1dda550cf191a5d288e180828c937f13bca5048d187920f2c1aa82c491073bbc739819b1a1d0b561aa82d4898314d426084c90afe4454879487fa2560e82436c6cd0dc121a614d88628a3313ac28c486390861b9c40e8797272617da430c5c70d52) (ReplayFast.packedGroup 6 0x566e5b68e2717d919e63368830889b174433c844d0c2956663358a52a53f13445a14a35957a501c51a406388fe018a013c027253d060e1c68182a40336849004eeb8da23baa003c0fb000d546e3208606a2cf17948b351f3847647ca76fc1171dbd241e0178906994302346504537825614da8bdc05b22f51c5e03087168e0303f438049bf867e26fa969c09325a50d5e2358356a58f546c6db46f5a87e4b1a1a2c3450de90196a1f806491a70b6c46955458ce25512967d43f259d4b0ea1f92c293e727cc5da82551b054bc68e592f08caf0cd432b8faa937b094412a89bcab1f1ae487b53e1803e4f8241ac43518610f1e1e384b501d605a441a5583886e10d45e8555d8ade407a8f6d47f2696091c05985bf0b3648022f1d3f7123248c485444578bc6115c29f91eca6cf0cbc9b34d318a6a16ac698555782824d12aaacba7269a29baaa6c6cb0d9a2ec29e9cc5f244e15ac2728ccb27a5551e19e898aa41308ec90454538d821aeca29912aaa3f424ca83815f0099541e2b58552a9eb00bc00d8fa5273253d2a81c055043153d6017801b253e079c1c6915d07ea08d4196821c80c711cc0318632988f147c62384dca82307c4a0854e183e253842ca86c116ed53860f88596a9af47fc1948aa4a53f00bc00d92c3253e0bc40f680eea98308342ca54ad88de10a20bbc5a102ed52a6533866b14e536fe0298dbe966352a45988669166952a63368671177d317e2909227133e317aa37c25123ad2c9e5c9866d164d2d3ea378330968f52a45a3866b169d52a633686731819529e2d7820c830707b40c154a18f1a1e6487a4a6994d2516c5d2549d80a601541104ee1a5520882386c70d1dc145de0c2815122ed317e874848291a31adc35f86bd11a204b40c680e9047e317a76bcded1dae080c797416fa7b605ba62fc5df059e004a615cc5f0cd630aa6dfc0bb234236faa4acccb09b95226128959aa8fb29443398a88a8f72904a2d8aeca8e314c41065141a11e4502a37c7db066551b669f8e35033a3c3a0e8d3370aa5073e0e8909f039d516e2d18d228e8f4c643a386012293177c772434986924522a2cc5250a3a03baa1ec0db01d6098aa0dc14118c54cfe33786691899470e29685a323864cfc9a8814102d6529aa0ac66f106150466cf859899eb19c441e42a98062007c15448359a06141c1e3416582ca19921e3c53919e90b2e36d83c707920b2c0c48834a81314e436141d5839a0ebc0ea540391021562a00d09325994fee28f852701dd4fe625d84dc8797071c0d783caa7cf0fe49f353ef87f60fc29f3c3fb01dd4f8605b92dea7a748d424353c38aa64ef629d93bca78316bc2db823d0b2d4ef6772855aa76b14ec2a953b382ae55229d8c4e10b2202ac6cf413d870a04f41f851d5866247541994ef3982a3bca9cdc6c70b4243ea211c4ff08454e5612180ee98c7318ca3f538b8d824c2c7b443278ce60c9a9c1cd1d079d46f616482eaa2ef07a48bb509582aa01327f6c6750801360e2d18d82951b4f1455646f983ae552a1bec6f906fa42548e38f1f2706212c42b91bd0f6e4494546437d8df2425436686e310ae1edc7f68195270644941be5383a2b229da7f6c3ff1fd942563728a64a11b12c433046f9a7061be48464c158b423052846d3c517911be60ff944906fb0df484a8efb213a511c9f2884d10ae13ec3d187b7211a0f84204833b0df14e1e05c821ca7074f145c851bda13646c4898859b237a075c68146f982021be2932c34f07451a3e346868f01dd45d6346945b0a0a4aea860d26525750c269e98308a03353bc1e7500d8b3a5062672c5c90d9233927fbc669184d194e40b88230ca5378e06c90c09bbb40246f1902320323a048ba8ffc9bb737746ed84c3097e375a6edcff50996376a6eecddd201a131c7fb485f90be087a9b7c5730ab54db61478654a61f4d0ca02828f261b050432a53099ed20f2a32ad3610caa3eda6a8cd1d1aa14bc67d78d50a1ef1af436090f6830308bc08f8180a2db08eca3e4e83a81245b200bc0171d0501a600b80689d2b005c74a4d9f802e367a2abc0170aad366600b8d989dcb005c7724fb1802e3ec2499c0171265457600b915c9103005c4404ce9802e33a26c2c0171b09222600b88888ff7005c3fd417b802e05ea679c01719e506ae00b81aaa323005c8c84011802e0042026c01700994b4e00b9410a59f005ca0152cd802e56c2963c01728014b1600b93089c57005c71552c3802e547a44ac0171129359600b8d649f4b005c7d252a9802e541a0fec01703f9155600b85549ed3005c7b452a7802e4f9a94fc01728dd4a6e00b938a9d27005c74951ff802e47fa94cc0172599433600b90cc81df005c0774033802e00ca849c01721254a4e60792d7140d465e3389196a4eb487497952678b3a360a8cbc29d232d499686986389c9719c4a7a4df99c9637e2929d2a90b29396600b80b926c252d47d58895043d17ee14d85c906ea17ec72c52478812102caab83dea48717cca744dc181723eac10f848d1b81347e2f08d1e866b02e419a524181360862374c6e91171367600b933303e24c9c25490fd0a4a36740d582ff0cc948e600b933303e64c9c25483eb0ff619948668525245f02ac27050af85f242bc066522b80a215623d2cc130f4a308a48fc0171b3e247c01952218d86487600b922ea437)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe220ed49f0839169607691ac8a2f11b478344959a7e11a4802444d9086207421b85f50d5e4f72224ce690dbd09d67dd8d190d6a4b7c029804d27ae02ec06d810d27f1073e9bb8cf32599067e5ad94f12265050e13a8143033e1b94539419f828609d45da86cb0dbe21540e78b93033e1fe45d5419f828609d45da81cf17261b2c36f884d033e05642248ba1089a2cd4a6c8d8f177d11363659361048e36b2224c6cb0dbe215440789e0839f09d40a1819f039e453c5d541cf8d9609d40a186df109a073c29094b5166a536488f8bbe839f09d40a186cb0dbe14b4425890117421ba45df8641262e181c2e3828f260a436c3398b8d18d22cd20c1d55718c905ae68c8fbb0c0a054c0ad92c48287050c226844904ea067c8e38f25109605ac3368275028611345958b2d256614b43658a4d013a49f45928b330ba2436a0b5d40702d62e949a68a6a82d7501c8e38855101e212c3f9884d0ffa1b2c53492b324e614b40a0927d07a629c42e8911721b60dcc1c88a1f030615b45328f510896073c0b58d248307228ca8d8d89262e3ec415188af0bba060c53692cf03e64572226c143089209d48e3884d10ae1e3c41887b70cd22cc4aaa8ba713e222ec359814126da0e4a221c64103a1050e13a91c710aa203c42587f310a620a4426878f033e112424a8f250cda06544178b2d11b2363c93e8fd50d96110c5268b33257a2c9c12881431a4617442268d6708960cfc2e285a50ad2145c7c4482f833e112468c93d710da05040a9815b258a20ba436d5171f7512562248275033e3c943348b311762471c42a880f092a516c53744958172056411082472681112613a844910da3c9433595a3172e4d3445d8a67173205340a28141238e2154407884d0ffa23e447e88fb10961b2c296927d173e174488b90db06f22e148f68b9b24ce4b748449231092a5232436c275089221b479291c7239e52a2436cf250cda19ac47e8d611651112613a844913b51c9e4c986de889319a43358b9c84eb21b413a84490e4d21b613a844912ea1b3436f837511de0504426878f26860a3c04e886d163a25c418d92bd14912c7652f934d1f762d9a4bac27508921c9c3668929013a25d455e8b7d257a0c6c4364975a8ee456452f47278d9a1b7c426878f0f46212c3cc88570f6e1c9a224c6cd0dbe215c3db912504ea112463c8b1d154e24a4147897498f309d422491590d9a1b7c426878f157a26bc5244975a9ea2ac2224c6cd0dbe213442b878f0f6e4c3c13a959d18f21b3436f884d0f1e112442b87b710aa203c3d18929051e4b6ca8594f517e231cc4ba91eca9eb14b4a7a55a183d62552acec6cd0dbe212c84d827518f256748e08c58ab3b27046b04c7984ea1b3436f884b213631e4acdd1c1187531e613a86cd0dbe212c84d8f250cde470463c55359f764f5ca8bc2a30099542e29794f584a6171c3024dc1a7ee05046e054458efa343a8c1c5cb2b4204a2885cfb10049425603e8056962f3e3c58b495f8cd62f5a457d2dd21124ad40eb848d0a260fd419684de8a8f19ac59c4443a62e1484a8d85df2306139213ad445221642544af84bd0d9a1b7c4258799109a1e3c3ac8375125250141d2828f008a4b04a8d856d07a650142f686050a8e3fe435e85c70d6e094c4438125082e3e0422182750f7a1bcc97088aea88b42544af86cd0dbe21343c78929280a1b84147866b25823f5cacd856d07a60b447c08547185e0ae457c5407804a447e98b85212a36177ca0994b50549151e3028ff90b8e151c129510b92be56cc49450958d9a24a4147895f0dbe21343c794f528093c4e8e08aac9e0305643788a351dc9257e4af86cd0dbe212c3cc884d0f1e3c048858b0e9823332c2424b1d8d9a1b7c426878f280a545c9a14a3587160bd44f9c3f5154a126a4f8c0b9223d27862d18f5a93b7264c37049c78cda19ac4f0419f833e27cc0cf89c713ae1b3436f884b0f3221343c7910a938f271c0cf86cd0dbe21343c7940726865014524828f053605045128fbb1469271e4e386cd0dbe215c3db884b0f3221343d1878f033e276c393d34322162b4c3938ae493b702744e3c6cd0dbe215c3db8855101e21343c7819f261e4d0ca85828f138e526ca8d8d611822567461849c7833e1b3436f884d0f1e215c3db930f10961e648858b1d20162c024d7c29b2685067e0cf9449135e51144ed49af833e51241ec9095135e271c4f8826104a23c4a4e3d535138d42560cf9449138e54d44f88f250cd656d44f74f139e1e425478955b5a6f60092ad9c28f1c4d54d62e5866905363f72a8bc28f29eb05047dd510b8d9a4d0c38382d72a69067e885819f2b6653d2868d0d1041953d6a7a82610d9a1b7c429882907b24b04ada81630aea38d478787672a2e56ee15c8b70ab6b15cc87655b3833e566e36686df109a1e3c9a19547851e546a885d10b29eb0a3c494510b9c4e067a84ac6410ae5389ea8d80249ac30094320951b1f6224dc151909498d30a840128fb103ce0e34a7a80eb0fbd1d2616d9546833f257c0cf89bd21fd067e4af8c690d9a1b7c426878f2686215c3db88550e92212c3cc87a3013a566c71381731ac209540cf910b15c531a636686df109a1e3c42b87b71096426c9878c691e4956c616e898a92bf1b344af4e2793ce389c4ff55ad88d2350aad1c66d0cd62ca2ad0c28f0cad) (q (ReplayFast.packedGroup 6 0x471c42b87b7224a4132565d08d189a2b2a846d143194d41c60a583990be63e4a82ec35d0e0d41368e388570f6e21343c78a790812102c88792ff237e04048fa50438bc24b3257dc66f1e7a410c9e28afaa08719bc9cf952d148d299e53382511b062e6281ec0e906a2356a63cd47714a5296e63c8a5a916317b44584a238bd2288a670c5e519c12e162f38b84a0771b448e142cb87120b2a29bc05d0a6d3b8699d8ee0a06f034c9d8503381ba504217dc09705f5247e6d0891e9b0f1b446c34889812a22221b2c22506c940c608592d2a05b19bc2d08b56a05708c4681434986920f3a807c2f927b2359c00d801f268a3d7c35f889326593d7e06691fd09653a8e5bb85b6989b19bc47594370296294a534d0d314d12b4621c85fc95972b2c5684c0d895e08325dad579176a3a8a493c41d124d0f1e96083c698030f6caae43c7aa3600941e34aff870a4e0c1f84ac18166055c84a4ab7870a079c0a88185214604fa558c675246d26ee1ed901e878f1b1c36f88570f6e2154407884b0fe6426c42687a30f1e26eca8d8df70c0a17745588f25181a19ac57f8f5f1582112c7758ab7078e4d12558c6050bba177c6fb900f0d8e1b7c42587f31376546c93d8f5d1e4a2ac460084011e3e19dc0bb4c0da3823032558c855101e19ac55b95151562522460d4ab7956e480c6914c0da056067c54b4c01989a3032560c8570f6e21343d1878f1582067c6004f5f9562067c8154f5d933e4d1462ccee50ae531366268c432b0a30ea614d45b14ed2786614866b18b126ee36386df10aa203c42689bb1bee1b844f08f5d0cd6516c54a4f5da8b62a9a4f0cc29285231624ddc6c70dbe212c6fb86e1205a14b4a8d86050ada171c6c8870313c2436c4dd49e1909a1fac87986050bba546c939804710aa203ca38951524e6048c4f0866b269a0e441bc88ab11523d747258f5e93c34d3454e89e1152140b6816866b269a2a5a816d34d156140ae5e9866b17e140a65f3866b17a1345629690da937726ec9398f430cd63d82680c53521b526ee9a68a7c82ff05fc4dd479f81da1e7a661ccc31a2a340280cc539268a4ab45994eb18d7a3ac26bdcd910c09217e00d815d10bd33861c38d7a86131b6c6708307215a0c2407690f6817f06fc05f4e69860207f25b8d1c71cd22dc27e3d59914bd3d4608883369a7f3d4469f82dd1f8d403e6fb8142a01b03ac0fa85989fc708f40774acd959a19cc57c4fb58dba50227cad01907e11d063a080249cdf4f6c7374bd78d46137a57fd12515212b2e33786711595151e5eb86731681134694f84d10a8d2b46568867315fd18ce342831524a20d3c85e86329f132f9434a816c9ee74b1474a4f4d97ba123c5fd4f478d860a348494f3b8a421212796c0eb09693ca6519848f143534b6973945d0cc934566618d1505ae34b2727c5e12181377e25180ee8ca7194c09442859f8e40147878ff9201e3e046ef8e7d067a018427882849c9710649cb8e569c8b18fc3534e3f8e42508a71ec05326cd22fe7ca88be91df0b8c246926e8c7b18f44774275a68a09d204fcb73013e30f255fc251157d384e96293169c2309448064193832607326fec59d216536b62308b529b27112c605494798b631ac2258c128f4b251c3d241f981d607e2540c2511501000e6d4918f0005363e28a9138941715d45054d738cc619942f384b29acf4f6402882cc9ac34b7c02880230176137406d92949ab706ac3314beb97d6523a6a9c03309621fea6a7c8d9012e487484680329a9b19c45294cefa7ea33ba6a4c5c90c2d2fae35e8bea9823304426e4d478afe421c2978c549a4b19bc3734d1fa0aa19dc81d886e91633e544584d1ba5ce49c49814cefa43a5022660ccef198211b48264d078a421392679cc27181e123c6104cb98b3619d47984cb787de2a942024cb584a2270a63cc673153107be0f7813e972f2e5c8164c69a53a1372625cda11b3e164a5cfcceb173e3c1a616c1eb0a7e12c42cb4c0b8b9218549a985f696a71ae435b8428905f1b0441743b98bce0ee45c240bf817e071411048eb91d619bc3388b52969b392c605867316992efe6a9903d08d640da4a3cbbf1896319a475cb630ce630b2470c94711d62382625c433086e312a5dfc435086e30ca5dac6712aed2eaea478ba7835623625d0c5a318fd2e7e2348f088a2f145c6754b9d9fc619825cbcd4f08d240ca5c9c5a319012e366d2948b00652cc62d78b30970b129c3334b358a0e1992599ccb70b252cc69fe901c924f02640498ddb124d2cb604f95908beb17d45914b299e5a11ac7944a1f9652287c234846d20612ca68158d4708d640a2537d043197d080e6ff8c9508d236a40018a6f040637f2593d2e728ba4ca2592d4a31c7e11a47224b1d996a32e2539ce4f2ace38f2537ce1108d2384a468c5d911a129b682c907908da35ca424d08f109129ae342925124ca0c52534c6851a3d287e6a484671a99276e86993ad265125d651488fc91f323e46874901987a16ac62248fd8b5e41fa47dc31501ca190a47ccf7b08d63dfa477d0d30c3e4ca2309cd5b0c26358a46cc6630cca026490e48af915e526468382db1e8d22be7b98d1b1e75228e7a6846b1e9d145e28b8f0c90db4eb421446518ca204a2327d07120ba193c7da441d9b261074a668d3c905f1afc21445f59606123c58d4495892a) (ReplayFast.packedGroup 6 0x5002319d327062a1a14535834f04b224b489586330d7235fc06783d9266b0ffc7f853278c7e1a1418a834f29be393e35c8e4ea10318fc13586db0c65234e84090731f3a419c7ef8d7109ea1844469531b990e2ef415c8b1a9f9f0a9c7e79349261134163908d049f9f02747e75309804a0a9a32bc66917c6210c147882b0cad4b6e2549250a4ff4cb435f80cca23b0a841be8ee52a6942ae21c911c9d073a0c6554a598bb60d3417c90ab170a4b0c953835914b1487e2f0866306520a9a558c84d10961ff484d8ab08c3f187c9d6451988ce14628ecc3e9270940963dc8cf09ea329b42118be49b9337241f84dd9a46a3d440434dd781b249fa0bac0ef243e08d40ba4c999bb232642348dd6868b35047888f83204a401c07d83449eeb4c6c4f54eab8d723dd2700c551090913de7bd84f71f0537fe98991d9066536be5498b51064f0d8c193434185ea3382139c27306821dda001c0031bfe119c157c2af1d560abc6d78e0099474a6419b472da7b60b3c65180d9169d0a069ed828107dd11ae235872c959716845654613926e3e8c019446b8c2611ac236904aa5a71af485590929f433e8414348738b4621ca968c0bb00a6181a962d2711996117c2108590a577332c70b84dca293190498b913726324522439c6d110e54acea2c84e090e74154439938ea55b4ea46ad529f82d60f1a0b7c27b02dd4a5602781b326114a3ea2c84e4a4b32764525888b1629461e14d8b20997312343fd483385f2103496847898b4232e40ec878890270ddc36881d90a6a204c8c386750ffe201441987ab0b8e4962939cac5029631b2933cc6b02962b0a932c763182148e65b4814b14c1456e36d83151cf624b2569c29b17c5231614d8ad2879323148ad93c907922c96074818c95a70a745694b1d964a2c7291bc18b0d69488690884b8a40f15cc83f502b87821bba6c0cd812055480e25184dc9b270a746c94f758d7a1b047ba51f5a61607f28f6c5390235473e9da855502ba156a8d6c38922ed463e86984e288bb14ec22e4027a7ce009a851cac318fe300c3148c869bbf356c0d582ff1bbe1982841c53916652e7625490fd286a2e7400e8022a0d308048ed4165894605927cfc6752575342e3b7809c839f0e140e74a6994d24942347c68f0cc5004646c86670a120042597c52127a52b3e17b891e90db1df490b811309c9217e059885e8d2303a407586908b3f0be46c1872288bb32a4253886c86fb2e14253832d09c50a1e201817483d3006c0f4815182a2508a12cc143149a096405c828723520db434d8a590d7e4bca143c3ff050e1a7c3934287949a52d412cca4d0286463c1be876f29ce144c597869904b20f642f682a71eaa4e6c567425999521dbc292851d0a4246b412c859f050e117435e86bf29be31242b6908320d241fc7cf861102ed2cbe34f918e86fb0df4595c3ff0e4f0f4c7f8437da31e14842f68a4d0286147434a864311f60d3c1be958f29bd0df68c78695028617b429086430bc252f41be459f8cc2199444d92a921ee4ecc90e42599df60964685437da31e14841be8727109a1fac3c7814329b23c7c8518b2b226610dca4b87090b3e2cba8e1d41322ba29428c7d18f149a050c3b7914da29a3c7a8d6c5e1062a1a149288efb1136128c954518f87a6050c87e83ff0b5e45347f7515d894e13728a6d47716d544e63c787a312d5447e179942ca22f129c019476fa66a1af43b74efba76643dc853491fa31a247a595cb2b1df616841688b608a47148c8a650f783ce054410d50c182ba5522856d0932441429e6548663060200ca685c6630cc2226c6ef476f895252f468594e10edd428e59d9497167d4136018945092d744cc6898b5a802f07ac4b5872b002d29465288fa49973076485442d1880232e478f428785a24f6c1438662a06315ac9de95069d3b19c414e90a69c97128c3324a6785f2329c1668b85012602dc95392c317ee40c2444c2f9170a3ee497683f30d362222526ca4d0dca3c7c9e285a1155529365268a67028641343e6814314ce392c29090fc9c97299c0a18a4d209a3a7252cc2f9196d29365338a4d0d8e1b7c42694d91c961b9452c50958b42348a725c1430a724a3c9934a4d949a1b1c36f88570f6e299ca3b8e4b224a2966a3c8a589c97148487e814294a30c049614a4d8d8e1b7c42b87b7109a1faca3b8a4d14a2449452a4a519c964d345284e4ba92e1b9452c4a4d94ce050c87e814314ce12a492886c70aee51dc28e869f0ada118483490750122018436f884b14ce12f47928a4d10fa24a41ba80450be20a4c38181251c954136a458d8295634b2c558942e9b0712a406690af0d7a48e25b6c4a90a724c0c999823d2a552bee9fb8afb21512936526934d16552bee10089189597168c5554abd805e07da533ca5b051e2bec4948a6694b70f1c5658a5b0dca2a6252dcabd14b654b255ec3c71596296c9cf8aac94470e2c5114a5b8ce619ac6c183c71596471c42b87b714b642343728abc94b72b2c1e38a5b240e2db26c1c3c71596471c425909b15033c4c6268a811b062fb263cd3c51761313642688570f1e1e8c3db819e95973c94805866915961b9454e4acb95963134338900b201e31e41288d8316a9313679286710cd2402c6264acba0162b2ca338a9d269a30c2565c64520160f1c8e38f2510ae19c43db8acb189b))) (q (ReplayFast.packedGroup 6 0xc8e14a8323245a55b21d3caed183a305ca3b8b4b0d8e46ac97f8bc905f241748ea438f8ac23a6a0fcc3a707a907be3358e66818b07bc320863b091a03141e38c0f184a07e45e7838f289e309a1c7c1ef078e190431d8c25004a2a4c367819f10ee1bb437786750b360394171838f24d240bc609438f871e109612880e2833f1edc3cb87ab033d0e3e0eb81d91a0630820fcc0c51bee18142ee947082df0a8c96740c5871e07bc1478641004a031457b8c0f02de0e142128dae82df07bc32080c50c76309457b828f172a0dd49a1878d0f32558a062c1ef0c7619048e38853105221341c78025013205bc5478a410bd60a8c15084250e5a0e1495380c514ca12c4add8a9082df07bc320878f071e17fc147863b10620e4c1cc83730282052c2128b4702de07e49a28b490ce6301a212c3f125da32b4106438f83de0a3c3208025091a109453b8bcf238e21343c783990282052c5e39345071d109614781ef0c8200948df879710ae471c14791bf0f1e1ec48928a92871f1e3c3fe8393237e1acca178bca818b07bc34f81ef03f20e3c25b84b5020a190401280c50c7616bca3492e7084a035c25c8389051e544432d8a1f18422a4c5e7876d83b246ca32dc65b039250ea32dc3c503662cc225cc373051e53a2212d469096e0dcc14792e7169e1974a7493fd208e428a1c7c099020a07e41518f69054207bc3208025018a03b406d84ad28d61a845a74349952219ac54441f9820a07bc3208025013226dc25c84b30bb603b406d80eb1ab607e41a49469275107e64db8df7097104160f78641004a18ec04c842503f217fc082838f22ae030439884b90966036c07592171ab6478c02a83d325ce10742f5943d1bf517aea3e8f24871f0f4c186810503de07e4320863b25ce050c1c792170bd612d634b832901c90e3e082814303de1904012863b01b2035c06d84b3005e12d41c786dd242112d617c8722820b07bc0fc84250c76190497384b501b612cc4db830d06de0f4c32d8105232617ae7f28f771fce34dc7df803d067a11a416d898a820b0c343208025020a34347f28ec71eee3fac7f38dd51f7e3c14021805f067a1db2082c41d172a2a4c2f581048cb70a3c3208247022e427c20e8d6d172912d60fc81ef0c82485c31d92e707a612d420e8b9515ee4d6c61244b583de190427e8528884b190401280c503f337dc50440c58bfe0d240fc802f03ee07ec06b87db084a03141064425869a0be434b833283f312e42598f5f03f10d268ab8f19177212ca0f7d50103de4a1c25c41ef83de0d24353865b0c010d2693e8607084a32b4a808099069246340f593ab0c420dc425a85db0d36198a345cb450ce62f72310c2a3054200ca1a4c6071c7a10942c78cad2a0207bc310830d05464b3c19492b10d3603947d4868b06921802345c3d31bb918ce63f8d1718d5188630384250c421bf478c81f48c431094656928704190bb6176885b1e350bb608f82ec8aab2ca467d44578b46352a1a4c6b70d7e0d243ca44258c02176c4aa433ba54e0fda0f7d287067506260c481ee86833c0c5378cbf194a00fc9368e8c867754048d142d99e9e34f47bf900320360b64adc41059a6e3f947f58fbf020a3dda183c1090fb5092e25f8967082a4c420e7c19b26ad069e030809109e2466a0c3c33d05ae3a5a0c0c24b244902fe3f38518804302fc0a186db039e4d142f680bf028600840e78307281e06040c381a7068201320d3c0bf0042073c18380b30676087a0c3c0bf0042061c19d8720830f17b405f904d00420c1c0c0940f03fa0cec8784181817e050c0c08021039e0c1c2f6855b281e217c0c38559009a1b040d382c90796086a0c3c181017e00840e781430b5e45b40c3957d0677075c79286690cde0b0496e8c3a860f17b41834181839e008405f8143073615649a286c124424dbc2d78d51238e0f6c232863f1e4a408c740884b1c72404c334866f058206043f98eeb18750c1e4a48f24839f02fc0a181cf0aa614ec0ac815d07b63aac16493ed0aa9073e0aa815d017e050c2a881cf1c4a2494440803322fe39020e7c0bf028605740aa8551060e49ec0e7430782b20f6c34585510bda0c1c018904d06160cec06b907d232a0f143108ff0867705640ae91730d36537c232863f1a863ff47d68f551f9600f419d830f2b610c1e2a8815927da057444092cc85d702741834021817e008429c93f52616050c17592cd08ae537a175c02127ea22049a2402180421af44e0940280430084175852129bd0baea5580212616096436192cd06e638a435a4021817e17b43608021282652ac12c909305920c2491382ea86134fac90242eba82652ac849957b013a0c241538ce0804314ec36080bf0a42108c28e84bb00420bac68c909285d7096497182c90d2a0baa05fc5e1062a523c31986db084a0c041c286c32812424c05f90810a42504a05fc315084a0c042f0948f0c661b6c1c286c32126057417c940924a21a14869862f0d3e504c2ad85af0ae602fc79285ed169a19c4816846a884b18cc9288e4f14d61094258908129bd29ae72786db0bc2523c535938b28124202535c5e1291e459c36d85e1291e1a1429c8a6b14d1393e2f0948f0d0a494418a94bd094e44ac5358e7b22ce18fc7275167a616410a535c5e1235629aa895d251094e178434294bd291e456c8b38a6b90be) (q (ReplayFast.packedGroup 6 0xcfc02e82272309256608c8f7f1ef6119c7bc4949844a089c7598e8b1ce523be0d98e72830301044668f371c3e06fc875411982321a647c3411991de045c7778229021a370c0898d0f09f603c408c8f6f067e3e047bc805b1dea1c4c7c2847b01ae2524a1381812602434c7be92b9061a455a4a4cd0f1dde388c0cec195110606748ca8e1e8303022c687805b0e521c7401b8f6f1a4e3cdc0c0917a91df35dc7c1475b8c8200923a1d3911b71195e52b821e8b1307ac17c858887cb0ddc8e38c9729d2252442b431fa2661e348d88377066a3edc171835d07ca0c7c0eb8247270d18ce15082a31ee5113619b833101662b3a18dcf330f1a444c8d892d511de4baa0a3c44d1586051c31943178cd24e7a0a3c657028e0c5c3208521250e4f4a18bc14706362684a9a844d158609449eb92d30aa60c5c938895d1a3648dc9fe8cbc862f0c5c601814706362684a9a8141089a2b0c79a8bc3070a09449eb92d30aa615cc5d0874702d63b9465e85ff0852127c7514657991a0c5c601831b028e113456189a104a2195c3348c911b06321c20587af2136256232bc44d273e2b0a0a3c44d1586313c0a38c8d0cde4e7a0a3c44d189e2b0c4d08743051e1d6c37387970cae0e646128147229228e232bc5150cad1d6e627831b062e300c33594f31921195e2268ac304a2195a3a1c44d15860944627831b062e300c807951b1922309433585150caf2e84893431d838e098218dcb81089a2b0c32b92670e86083e18e820f0eb61d7c99291030f6a0e6418d840e8e8711341288ac28caf2c845c0844d158651bc5c0829506c6113456187b10f5e1dfc3c78b2d0732313c0a094d9191a31fc13a8077255e321a2c4ce071c8511362268657135e2e042c482e31f9e1d0c6468e9d06c62c822c4c9af1702162464385a1089a195c9a48c8d0ce20a74504885d0dce19d488987970cca0e4c24694fa941319c414e86e71aae19324d7c589190e168432b831718062684a7982f9191a2c8414d953f178638244d78687035647fc90d49af862e300c32b8589190e1684a798c8d16420a6ca9f8bc3070a4cb40f389a105f222d42268e0927f649d48d5941323aa313c1ae866f216d262e69d8c490cc9162632b8317180607ac4c58b811c0e16224c5c657062e300c3b78c4f03d6113418686730dce1e5c4c58c8d0e860a3c6f48e3e9317195c18b8c030ede313c339829d131511360128c8d089a31ac4d78b811412321c29c9504941326bc5c08025191a19c43738797053a0e640a0877318fd26be0128c8d0cae0c5c60189a11642202482d8c4e90130be4355c335285a35e434d86a5282649d2226cc25004a323459086ab170219c422646ab8cae0c5c60182f910d219bc62788092859195e18b8c03013a32444d08657189e19ac3558c6b10ba444c4d78c8d004a3ec448391a7190d26be6488657189e1aac63591871a551aae6488657189e26843d68c8d282a21bc4d789b905c6268418b8c030f5a32343558c8703d645ac1fa859b070a3a224d7c3171806123424793e3190d195e18b8c03013a3244a038c8d0b96195a4c5d2130dce091c3cb8de928fd25ae90990b70dce091c1ae879726c23e5c7db495998fe16ac815495587b63aaa4a4c28f0f6e4c32497c0ad26d255fa492c6e70f564ffc14790b71ca649a218bc317237e1e5c4924317862e49a43d58924862f0a3c18b835d05c60c3c1988b80862f10243db83169257091c4b543178812497c3d8828f0f4649a417186e7062e2e044958c4f0cde19ac6468533192124ae19a8ac3033e249643b8ba12055220605c88810f621e3c3d1913329f22d6a440c40b0812091c1ae93871f6e075c79546ab989e1684648933f216a1aaca31458998fe22042ca85930b12340c601892518d516262c48e42924b2564064488183ae07ac6018ebb2381216e171828f2ac920861788332902f07cc6a947ad804a1e563208d848ef7075c85447738b3a211ca0c8803048e505a381cb03052a2d72376c501272919f635e86bf027d196e00e912e8ca7023c94046518aee16ba2fbcfcf0e8117ae0ae90928b3f53f458f829516fd12e65268b0d1496465c56a44b584864a6a20bce3722650f56127877a874f0ba49c043a3a09a12ca191c6d3074255cc89842e98fd61e3c8388830856f051c1268ee6856b0d8c1914297852e305c1d18c19056a2f241d386750cee306c072834d05c62d2c60e802515162bb414a91c706c6213442b877f0f1e1edc1908399040e475a15ac3a30cfa0ddc15a8cbb0dda0a3c43788770f461edc1ef840905c60d74187833116950ad614b8c170746306433a867718360394171910f18390a5e14b8bc906ee0ad49b28aec856b0e8c60c867d052e2f241bb85c912562bb414d8e83195632ec8d9956524be1e4474387930f1a19fc112836910521c0c1399135082e327c30c429787ba0e8c33e8c190b920f5460d86770cd22bb414d85f70ca6194460588171042159c3d687b70ee61e5c3e387cf0c2e467c38c82b7056a0ba41b1829707320b84207819d1c450f562f683a3183a51dc5a582f90cfa1b7c42b87b7109a1e3c4978aed1e7a50dc4d7866f02822e4460488b51c12423472c8d790b3d0e8e1d18675074f100460e43a387aa494418a90d3074e18ec1d18d21069d0e9e1d383d595da306c93e8c170b9619a414d8fdd1839) (ReplayFast.packedGroup 6 0x3f146cb8e730366386209bc137047a163485d41379ef601840038e1f008202947c184f7045204dc3948cfd067239cc11c9190834713f405281610a5106060038e1f097a136c4668dc2826f158409b856111de3e02043c477038a021a08cc50b296d02867c3833f1edd01e671180f32519001e00380a10231002e687804100f2388cac48dc52342370a003cf810232060400581a91ce606ec7778f7f037e343c00385611f0613ac081811908ca01040528f79007a4d5c20992b70e1e1c4438c873b0fce4a2c6e181a31d66085465684dd08b1068e003855f0ac6016c046812723121bdc1bf85d3107e1e6c1d0400b801615ba0ccc251136502060df808082e30dd4a5094048233002c2e1407f8a1a1a9a005cf8100fe3dfc2a280a51ef205c42b58119097a002c8ef8d0e8017002c020803d26ae1c443df9179030306047bd4171833212f40b8419980fe3dfc7bc800b0a8a01040d181bf0331068e03f8f7f1ef2002c2a28041014a02040cccd0f007a4d5c38887bf22f210fc7bd841521a63df2005c0a508ce11b47bd800b1a1d046608c8f7900fe3dfc020856b14263d6451641199ef201fc7bf8545008205c423281811ef6104c0cc81a31a1e00f408c9356834715ac05291de83333de40c08f7b0ad6029426584bf0992370c238805108b23bbc0ff82151d6606648b98d0e8333089402093570e1e1d2c2dd8f8323d639cc2af90b321cd060623a8f8482e33de403f8f7f0a8a010405281711ef6002c8698d0f1efa11b401e9357097e105408c41719ef201fc7bf8545014a119c209857302b206a40dd81bf08b239cc7778d0f1b8600f40e784cb0233524c388410f814a13f429480a182c23e0203fc69f1f0901067c0810f1dde0654130817103fe01fc6e181191a1e00dc079805b011601047bf810f1dde06547c286950d463e1c7b7833f0302028438d91af1dbe088caa18f8283030c3418c93091e6d05c60208f7f02c311ec7c2413382c6057c099855280ff043c777807f042e387c0b08d0f033239cc7c0804119f23dfa0b0c0411efe0654a30847d1f0101fe0878eef032a029412f807f1a1e043c7778195046639cc0cc92a51c3d01060878eef032a0984020810f1dde065405282171c3e058468781991b8e39ca0b0c07f008104e674986a6808301047bc41379a3a39ca088c0f923a6028a020c195014a0104232846d010e343a020cdc3021e3bbc0ca8041022203741e14111821e3bbc08884cb01f204dc18691d3255504de0878eef0222132c07c813703fe474c7564137832a043c12e8eee808304646878dc31ede01043e081191a1e3dbc6e181370083132c38f87d50fca20ec0208ecd061a0c4479b8f871eda09f46b58353060a3df43229600826f3dbc687805b0996010c045810f1dde1f243898ea50302349c09b8e1f00aa04e40b08f7b0346016c7398f8108ea05c44df861f1f0d05c60b8829682c3387c0878eef032a104c275845122f2114c22086d50a8a05840d18ce7042239cc4128eb3045626fc6a441399c3e016c017812d025e39cc7c08eb3045626fc7c38ced1ef6104c275845122f2114c22086d51a92339c4124137821e3bbc0cc8f811ce608fc7bd8475026e078401781390c36117a11fc413088217b46bc81e0823304647c2419d83c239ca08cc195014a021c2408f80822313bc2768f871aca3e0a087c195014a043c68781111ce6065c8ef8e1e8223043c6878195014a3e0494491e91f06044423e80f082230294043410f80d6091c441810f00d6091c0ce410f847e3dda052cd771f060294777811901e316ec7bf40a59aee3e0c2d480db01ae036494c81151b863dbc0528e1f01e21d3c087830d06220fb47b68eb3045a0a24181820502424922087c0f10e3e035c06c80db2532370c08c8f7f25563de2078c0a51c3e035c06c80db2532370c0878d0f0b5204443898e23033239cc09b8f80814b035c06c80db2532370c0878d0f006e16a435d86c1022204647bf80d302622684052827f1b32104415582a50bda0c347bc84cb25561c9422040a581ae036406d92991b86043c6878037022a3dbc08c8f7f022203c46938f371d4a0c64388871d12b202924d0c1151ede035c06c80db2532370c0878d0f022204647bf80551a4e3cdc7bc8ea5063247749554137826e07824c8c5bb1f050fb62d486bf0d761b0406c830d06220fb47b645a99aee04647bf80db01ae03647c184ed0b763bbc7c0810f253204546878dc31ede16a47bd8991134211d430f84612b1e186a4d0c11102323dfc07891f10301264606b80d901b604647bf8f830b763bbc94c89591b8516a606b80d901b604647bf8f830b763bbc94c8dc312b226447be80d701b2036c08c8f7f0b763bbc94c8dc30116043c687805b022a3dbc08889a1061a0c641888f371eda35ac7c385a9137d268606b80d901b604647bf85bb1dde4a646e1810f1a1e13b408880f123a620ea4c8c1191efe16ec77781151ede035c06c80db2532370c0878d0f09da044420c84c31342264438f871b0f921ee42b389af8b3a125a4d0c1191efe130c08880f101b20c3418c83111e6e3db497486452a8125662658f788303561c75241119f023e144ac84650c3e3e1c08c8f7f09de256423280f101b6035c8698f791efa116c2368091097e00bc00f8d0f26f2044408394651dde3dbc6e18e730302)))) (q (q (ReplayFast.packedGroup 6 0x12643ea86fb04da101c7b64071814a0254866800b00e101d60038e1f023e002c7be841909e2010405287c70f961f4c311849902fa0e746cb839b1f063acc7bb8095219a01c6203942480bb39cc7bd800b1efa001c70f80411a1e00e402e942700e2159a02ecd0f009639cc7bd805b1dde15847c1823700ba4a7447c405d800e387c01c800b1efa3dec278804100ba3dfc07f91f100e902869ab80ff0269017602d83471ddd012e0038e1f1ce6047c0058f7d1ef613c402d8eef008201747bf8f79098e370c025942704ba0d1c7c140718f961f3c3118719018633f2025c05b1dde012c8678f8080bb002c7be84bf1ef1016e07c80f101f208a40058f7d000e387c0208f79008e01c47c0805b08ca11f42378d0f1ef603ec03a8713034d016e02d85450b85016e0038e1f1ef2011c07c800b1efa010402d8eb3024208042bd80a1029d016e7bc800b1efa001c70f804100b608e48478e73023e04646e18139000e387c08f805d097a01c40058f7d1ef2105407c84f304520244020918b0e521f4c4d7405b9f02016c09b856c827303eca224137800e36ec2ac405b812a3e0407c82470016001c02d8137268a156435e82211a221a646aa866102864ff202dc071000e387c7bc804700163df407c84f30452024402080a51a1e03ec8bd805b284e3e1492b86a324c63eac8ab8d26826f3e047bc800b1efa010409b851d0efa370c26381810366284209bc00b014a14a43be84e28143225c14540719f0a1a8c34a80a080b7002c7be80f909e6001c70f8041014a016c01c80fb00ea1c3c3e287b900e20ce4077850309fe3e1c7bd84190ace39b42ce867b09390466263888481f33e047c180f9023204dc0ce813902c223e20cec1371f0604640058f7d01f23dec27880610122001c70f80a50a0214a425e942712923e1435186951ede3e1c080833f0e521c7446681618efa370a09bc1371f0504e60038e1f040e073a09bc119026e03d407d94451b8504de09c800b1efa03e47bd84f1083204647bc81370e22001c70f804700c2024402080a500ea343c4a487290672058404986ed1eed058605281390a02002c08c8cb08273002c7be80f91ef613c420c81191ef204dc3f18f7f0206259a09bc7d300163df405281371efe140429484bd0ca2125a09bc7d30ca233c208cc1611ef2002c7be80f91ef601047bf8103097e3e142408d0f26ae02fc38c40f980163df400380411ef203e47bf81030232119423b8d0f26ae04d638c87e712cd0466285845b0842001c087c5590ad903e6285846f08b601e66cd856c8017001c70f8f8100163bbc07c8dc3040e073c8fb80f91b86002c77780071c3e081c0e78f79008e3e0402081a3097a04dc687942700f103e607c84db1efe002c7778991021e3dec0058eef1f02001c70f90d30232119423b8eb31a1e194431a4119847a0462087c00b1dde03e426d8f7f097a3de409c8eb3011a08940ce8135021e0264052833901de090c7bb419d88ce13ac030940c8273043c09a823d296d04d607c84db1efe002c12f410f81f2136c7bf800b1dde141c4c840f9826a043c7bf800b1dde3e040038e1f01f204e47bd90bd21a651342bb84771d6618d468741398272343c68681350016001c656821a8273043c7bf84eb1ef2104c03081350b36002c7778103000e387c023848d00824d5c95b870f0f8a1d2c22986d5195a3acc0468121044a08040ee92310de6421c29a83770ba6442209ac00b1dde043c4c88f7e81f33de4232846721a63dea005cf810016370c07c84fd09b606ba07cc099014a3dfc07c8f7b0a0a04d407782351eed04d604c8f811efe03e47bd850521a611d47bb8359027103e60208f7901f2343c9ab87190fce1c4c07f805b0016370c7c0819d1ce6078409a823300363acc04681bb045a3e0c2839228837713ac7bc8099014a466c19c80ef0a123e1c329833f1eda14647b784bd277d06762758f81033a01047bc80f91a1e4d5c387873b0e2603fc02d80a5073a3e0c656817b1d660ce4046822b233506760038e1f023a047c0ce40f98016370c7c081c52469002e7c080071c3e002c7598205039e03cc07c846521a6509a07cc0071f02387c0058eb3040a073c0798d0f1ef2011c0208079097a06ea079c1c51c31002e0458f81000e387c02081351ce6047c3aa8f83045e002c44a833901f23dec27b8561231603cc07b8d0f1ede071443c8f8481f347dc7c0400b9f0204d473987551f0608bc0038e1f023e01740458f79008e01040528f7f039e03e40ff828909da3dec28290d300d2119423b84750672458c005428988ce13ac12ec39d0ac21d143e79276826b04d40f0423f80360e3499680ba839f073c7c0421189d608420e7c1cf1efe03e40038e1f007e026c11f8f7b08ee434c7be84c301461c6c3dc825c84bf2644777425d88ee434c7be8f7f00823de426f8cf10aee16bc7c185bb0b3a3bbc0e28a12847f3dfc0038e1f007e13ac7bc82118996119c08841cf9efe01046878d6f1ef106ee0038e1f1d66081468780411ef235bc7bf8f8109fa06be0b0919c835306a40d78f80835308cc05282648303001c70f8207007e0104739811f03021cdc0a785451f0211f42b64181800e387c38f88cd098e3de209bc4bd091a136c0c08f791b861c7c38e808b01ea1cfc0d48eb3217204da0d4c0071c3e144c020812106ca) (q (ReplayFast.packedGroup 6 0x2b62211d1bf2a5e436a210d37d152510666bc81f68827308c208d3c5052d101e33b8cba87db174483743b3810a37621d0d3e720a10e763f587fd021d0e3e33593f286ff228c67f43698a724d14a1a87cd042a4cca1b2c5db1f3226dc25980ed01b603ac956435386da20820c0c1811bed0d3e98c8612868f05ac30283db11a10ce61e38335a1da05ac2b9431b8d0a46aa04fc09f1565011e01f804719350c665f98a0502e62e3a188d3fb1c890c1614d8b1a85cb0ddc5c7426984da15ac13482730523270c8888a2c846f191451982370a6a37f2134c26d0ad609a451b8641283a4d2451d866b165e286a134c56b04da09cc4e18a2d0cde19a450d8a3b244e09a42469455146509ce2b5826d113e1e5451b82730cde19c450d937b13d509ce2b5826d113e1e5451b8a2d04e60a4450291c110de2204a0a8a1a852315ac136889f0f2a28dc14882a585362762148ca2d0b4654fc4fa829123da28ca148c773107a15445e642738ad609b444f8795146e28b44f58273146654142a8877284e715ac136889f0f2a3dd429c8bcd10e209be8e08a2c84db09b4a8d828f262e1af4832426d8ad609b49e28a2a84db15ac8e3884d0f1e09bc136922704e648dc1458fd505224d140a08c9728ce280a148c48d1452471c42687fd1e4a15fc3348a308517002c868427384da148413791c7109a15ac01094b5013a53644f48ce513b909be2b5826d16da28a478f426da38e212c84d856b109a50548e08a1284d350d429c934502724cca12fc34f22be0cc212ec19f0dcd08f69f38142846f3ca451d4233905e1882112c3851f29086e85f816c83c32ea4584897116c9073e5d28b0512e22d7a0d9c6cb058506be7c481c7083906a67a68c048347451454140ab8ce620f2043ca4b0232330a025c1d90635006e78c86048017006c04381b3001600741c293a50096021c0d9800b291602ac0e784dd0a421a7c28e93e70ada4102043c4a903465384634400b839e006c685948b028606cc00e80ab00161374271869f0d4a1d8c9688053191e20c43d880870eca12e40f04087a71206a2005c1b3003e00740a1801b1a1608342cd8d95274a1afc0058c8f106221bc0439131035d02ae06c80d701564a3a005d27d001618120f0cabf0815073e29c8553268a073c028815b1a0e15ca0e7d48b0a7236740d9c01b1a1606cc02441bb828e2c542258af683670834a4584a9094212946ca95ef254e0fc20d1d48b0952068c79894e106021a6481b81aa8017050c6b4808707a6051c0d782b9001506be0a18bc5166e29d41b182510cf2229a043c14316462b5433680868353050c1e9859f1e95069e2cf8f54834712a45f588510766199440b81f10d1206aca2c922e80971634106401b8036522c0d181a7035202e405b804b1d0a4f020d4d527034d012e2cb86c11e92367a00dc4a1034e1634254809900361a6c1b691ff0d42090c5bb946907e6514c1e9834f0286332c003804b028d006e00d84a5034e163404c81a921e2188401980b709ae475427282f10a421a7c29286ed28d215b41e9901e83530cdc19880b705ea00ca00dc1a7094a1284016801b2bde1bd20d3cda11b0608340d386a509b9069e26e85910a7e368492681a3016e00cc7238595259e40d4198827b01621b0435c930329c2360c290869f0a3a1a64211856d0efa3d449f388d3052e050c9258b93071e193a0d1d4e109c24a844109458831f472c0c78558833b163c84b419184ae49ac2e241818bb6033415082a327e212c4019417d8a5e2ac20b0c6cb256a362c3d3413980a204bc10a815e826f0ae400341358982361a08ccab308962a4a087c52f1b8103fe05c8657066903e636484490c2d00ee07e93710076485207bd21d207903ce059833281e332ec1bb95652366497c33b867f0f2208941b48272814f192420040a58cea2532050cfaf0322063c2c940879d42292a03ad39f149501c62868503090501763b38e3480b7016c025c911204d01064fd8398800f3e04003846500b6343c025800b1efa01042378f7f01423de2003c04b00ba116c2108007021e3e0202ecf7900b6343c025800b1efa010427f850b1efe3e0c2369357052e1c3c2ce902480b73e04025805b1dde0294043404b80b63bbc0d48f7b00b63bbc0528e7300ba012c2b08f831f0207142d981ff246a016c7778dc301e6073a025c05d0096001c70f8e73023e002c7be8f7b083213c4030805b1dde024403a856700e21cf43e9871d1cae12642bb864501e23e0c2bd8eb301f207fc1098dc3007e028c07b80a70dee3dbc186826905ca4b247b640f980b63bbc118846503ee006c9bc8f8081e339cc02580710e7a1c7407880f903fe046407f8eb2823307fc02d8eef000e387c04a82131aca370c7b7803f01ee028a07fc05b1dde08dc0208e8f07ba48fc7bb40f19ef6002c7be841909e239cc025807508aa01c439e87d30932174472b856708ca01740038e1f023e018404880a51f0e183c32392171e6e011437b826f01e215f475940f980b63bbc11b80a504c503c6030800b1efa02440038e1f023e106402286f700b63bbc11b80a504c6001c70f80450e3a016c77781ff0426370c14880a681870fac255407180163df47bd8e73009601d42b38465083213c402e80071c3e047c0308091008202940be839d1b2e0e6c7c18eb31eee485c79b804500e2) (ReplayFast.packedGroup 6 0xeb637d88f101120234048808f075a269c4dc8999280e25443358e4d131a1c4e483910a875b0ebc4908589075a26321d7c08d011e22049ce8951051e4bbc335866f075e269a37dc6fb12421ecc46a46fb861a0274044808d0122022c04787130ede263437d87930f1a1e048898df525aa26643d689648e272544339883d22064d0c9e5828f1c4e26621d7cdf713310eb6046809126464714a87410b9dba3ae43088ed0820f0224077839b011a023c3e18ebd2532041c08583af075a3362387cda30c22332c6d546fb92e2235237bc00b12a219ac33789a70302266237ac25512311a3617c90af24fe4824332467b8d7a14f429c853b0b523d7c42f80328c974b7433d9088889b402c12c91c710ae1edca3b884b21361a342268143149a16248e388570f6e096437a89291732192c5cd46f582861bce147908c889b050c52689930c8a09642008f1f1bce102433a859b048e04041ae91ab089a2b848a2910f25fe47e2346d1c116a919ee0eb848d24fd1136226949d123d195e49a85f88ca717b4153464f91365162324c539185a033c98592a682cb03b40b2463589ba139405a85748c3f094454f461b8b520aaa30bca931afa2e52309c25513e9183e9618abd07e517968f383368ba70ffc78245c391ae04dc48245bb87a6051c6ed8b03026e2e8a2d4c0310bd216a22d9c0970acd16a617b85668b3b00cc9538f488b1f13bc019458d899e0aaa2bec05f150e1b3c07845178a2e2e7c6eb88488aeb026488b45678cc6333c333433d883a32cc0cc418781fa0cf487281868ac730840cc8bcf056e2a4a2a0c251149514667b58e0c89ef095465a44f1859e4f247eb44ef84fe09f444990f089db517c22f44eb97ca1a7c0b644dfa0ce385c83b44cd9c2e4eba265c6430d0a23ea264c63f24c9131e8e3884d0b4616845b5867918e50c8e12a825113590b5e1ba953f290a0b5c19144c38f2e4e4a260cfd91a6512e60f38b85243a4b0c9048662895719c46c9448984ea43b402a82ee87cb41a44bc426d93fa4f1450241339f26050476d828f276d0176134857280833c9433583e50266010452d94d513f101061f28f250cd2471c42b87b72a7a191445c878f07ca04cc3638489008209b413a927d136228040a092bd0ba219dc07c82d70731010609983e511721e3c1ed82610912471c425909b02c6010414792c12a3615d402e901f1e1e130c82a85bb1f364052020d145008104ce25c800b07ca3c9433488b90cf21fac322813313ce12ac0bf89e32ad64fda0bfc00b246e09d41458d6128960122099c4b900163c9433484c10c8a0f9425c8133001605fc31d941d0aea25d20bfc645238e212c84d848907ca12e4099800b11721e3c263828f07321d9c33b92cb02fd131ea8d8dd90aea0f6c261c1632b2e01741588b708267002c91b827524fa050c14592f527c204cc96f93db09ba12248f2832b0d3e4b1a25cc3e51e4a19ac33488b90f1e19144e38a5b142e22444da828f0542471c9a689290726212c50889ef06e6426c9698d29143219dc82a92cb0b3645ac50a43e59e4a19ac334864507ca02742618a17004a12e48e393bb1429130e1f28f250cd2002ca0384c1a8f228ba1f2cf250cd222e433c84c107ca279c4ee875b29aa181a1f2d40707ca27fa260c66b0cd2285c4fc94d5078d12e648393ed1f6109b61e6826c895719e44f244a58e863e3a177c1330ab506665078199082600942524199941e12e436384ab141a223c8e3884d0f1e51dc8a2892913be0bbc1c989f713da0be45038373154a22d4a2c8de7296a066225cc29b091112ae50784ab28ce104a255c025141e129637289b2893b206414d8cd48913276424e848913a6402c4e5449d8912274c4ec9477138a127405c83e5139212940a089a518ca19a414782cd13ad12964ec848913a6471c42b87b728ee271424e93610caa091c14793a6893b27648e388570f6e44944d5448993b21b1c24491c71096426c24e83c70c0a4b047dd85db13aa05044eb8963198e16844e4800b13a112764ec91c7109a0a3c3c7848907320504136c55b04da15ca244c9d9139a1274244810e893b471c42a87f9139d12264e789d90d9612944e684890dbe21343f59355280e54da244c9d9078e272c252856f0d961b7c42687eb093a49f432093170bba122491a804f1bde45cc265852720f11296134899f13a24ad47768513088a310224ed0f3139912663f887ef0fd61d84423880b0999125e12a948083034f7c0c0428b851651c201dc2dd007506262a0818888fb1adc758447b87123d9a23bc507181911d6a478d5a88e3190462340478072011a098c1311a5d116e2f291bc88b33464a9a44559a321d1a229c23b23b10016346800488a3025c7344449832a282a220c91f133910fe1d48e6e8423010c10844238da214b48e091a5127621bc2f7903882c34bc473b410f88460a3c0878ae902c22bd4335930515ed108e0878ae908462bda0b0c10f15d22bdc0b0828f08470f1c805841282c32bdc0878ae905de104c9828673159253cc8a28ad8821f2bdc087843f24fa2bcc36486df109a212c3c78fd508462b640058aef02c20a5a21fd1c710aa203ca3d91c7109a20b440c841328ee2b2446383e515b2202457a86692305043e57b8aeb269a22ec8e38a41028221343f587fd004a104ca3b8ac9021e02e41f28aef2696))) (q (q (ReplayFast.packedGroup 6 0x22006c0010c960eb4190884f0ffa1e3c3bf808b011e0f1c52d8fd5001a0c946fa90c711bd003608d80890c910006190878f00020a3c1cc814107261acc325877f0116023c9a2800d11ce567c467400d8ffa0234048858480030c8408d864b0f1e00046fb8fd5004612a43fe877f011a0244045808f0019008e3c78fd50ffa1dfc04680910116023c2718051268a00361928df500131614473400181121e3c190865902360004018802f0a764ed465484a70bce10a485684dd0c5611bc95d400181121e3c19086590c96214c414811b072a03e4180804d0112046c32c80f9060200cc84983750012031c046809102820554097812d07324ccc0839181004602ec3b1905f22c2036c0008ea91cc23374761819b00cd0006096812f02360034000808d0cba197c302957105621b6c2dc8ccb09aa0ed4085828907ee3b547318ed319c63b142b082dd06ad0a2635686b1051218621dac08d076a0efc7634289801202340858e5b1d6a335c75b8e9f03360a221fbc61119b63a9c72f876b1d81041e044811b060200cc0978ee5011a022c6508da70cba197c1ec8db3280255c426a83b50e1d03e61ba86b10236022437983f7020e1f0c097921d0066181407c82b087ef046c044808d0122023c75f8667025e4872083c11b0112128c6fb82b101f200cc0aa812f017645841fb80d9020d0ac615883ac8de70dd435883ad01123eec02680f90563096447f40f9875a046c044802d144617a467090a70562135433a80f8872b0eb4190884b2136214c41487fd0f461e3c08d8089072a05047dd86f30d7a14f484990a70602288c33a82b10df6338426a86c91a921cfa37dc3ad04b2542447f46f386421e3c710464b90ae1edc3c7811b0c96423408d80891b0653cc17c828f07320e4c0a08373265a2a94205824726c21062325c11b0f1e0c841d6884b21360224325858914b60a3c26b839306e64cb40f992750cea52fa325c8570f6e046c379864a8cb31b041b98e208c97046c3c783ad29e6213c3fe83930d660c9486389410c96250a192c08d012216144bf43218f46046c044865906421bec49f8e3b121e360c37d86590642215c3db89570ffa1e3c0468091064a0a3ca8c83928df7196419087fd0eb2046c04680910116023c96a86fb0e321c6c97d82f9116602e4a1686a11b991c6608d80891b0612a47d587188df7024404687fd25aa1e8c3ac811b0116250c71d92fb1216162445543258236423438d43218e861bec147874b0e8e024404687fd25aa0a3c3d1877f0116023c19083631192233c71d800b06491d2e3bf808b011e238c190836311951d0e3bf808b0e861d2c471942b11951d2e3a1877f0116023c6fa874791be024404687fd25aa239c3d187590236022c71d92fb11b61dbc45046fb8eb20eb4046808b078e1bec3bf808b011e1d1cad388ca8e8f024404687fd25aa0eb41e3811b0bb61d643a0871900164b8445947438ffa1e8c0468091011e256c4a292d512fe002c1f189168cb3215c3db83ad097a19643a187470e960f1c58388e88e97024404687fd25aa1e8c3c7877f0eb2022c14786f711ce38ec97d839911b6506c4504747812202343fe874325aa12f43d1874b051e1d1a3a5c11b075a0f1c52d897f0b121c923a3c7a30f1e046c3a393431c7623fca7988f48e8f0eb43a18091011a1ff496a87a30f1e1d6408d808b1c764b5c97d839306e61d1c4bf87250b1222da3a3c11b01120a8ca79826d0e3622948bb8e1300491d0e25e87a30efe046c1d6895b078e0a3c37b88e31c7653cc48746f78116023ca8946598cde473208dc6590e8e1d0c4a583ad02861ba44b091c7109a1d643d187fd25c225cc45e853902361bda3a1c6590e860eb23a3c659075a1d1c3a1cf39113119663a186590e8f023404783ad238e21343d183e312361ff4048800b264626123a1c3ad02861964046808f238e21343d183e312360e143fe8759132a022404883c726464b844c288bd0eb607ac6a28907013a3b2c1d886328cb30eb479c83ad0cb213543a1927d263e251239fc08d0122023c1ef873e8e870eb432c84d524fa22e40468091011e1e8c3fe83e30e7f245c005932312fd1966048808f0cb11c663d18759011a022c71d87188e4b38ec48b471b8ffa1e8c04680910e4a38ec38d47258f4638ec487471f936e0a2a192c8db0ffa1e3c3bf808d0122022c047828f064a0e4c33686730d66246c48585851f3212a448a471ba5aa245238cd2fb11491bee47192fb280e228237bce3b12350ebe1ed8b9e875b0eb4460808d25c21d5c88983af0dee26321d7c3ad11824b843ab91b11c7624843b0800b12a20ebc4cc86fb134e19ac37346fb92a21d5c8d88e3b12421d743c0808b011e06042ed88f10ce653ac19243af875a23049708757236238ec490800b12a21d7c3378846875b0ebc4c68719100a1eac1d68e3b12410eb638d89a7075e263437d88f10e32200c42383ad1206022c04783850b4253cc17c90511332262c3378dcb0172254238dc3af131a1c6440188470cd219ac4cc940712a11c6604686f7a3b625ea1d7c6fb11e20ebc49086f716f20ebc49086fb11e21bdc631912d028222740ab92010b36268a1d7c6fb075e23c237dc6fb131a0234048808b011e23549918363052a200237dc08d011e1bec490939d052a235237dc30d1a16254433994f711a9) (ReplayFast.packedGroup 6 0x82c93e921884171a4c1ed86990a1a082c2868487039201c2105c56d0c4e00320e6d40b0d320e141a78185004e11c4a1e8509242e13842b6832d13e6073201fc69328160a84151828f061a0f6c0ca86790a8a452498c92d308aa16bc78b92171ed218847728b4f0fb604740c2813f0d32082c9ed95251dfe0f3c1a086c5021e1554836854102ee0b0c01f8ade8cf319d42008675051e19e455c8a87237e1684ab0878c8cf319e463085c117f519e614786790eda2fa233cc675051e052c1cc878d213649f4ac044d5a80e1c4a214c28f068e10a45c587d1237d10a61a3828f028e4d0c3cb885721310d1e33c8c77068e051c1e3828f187213548e38429109a1e3c8df8bef29e631f4335883c868f19e463b9407155e0d1c62b934d028d0d1e1a3879710ae471c0a3434789aa19e463b8459028250141cc8bb3051e0d1a33cc679028e471c42b87b7109a1e3c2f684d512da2c4479e8cab0cde19a45f78c3918fa002c17c908d01f222d470491188577542489884fb06ea1edc3cb870b0812102c9a190f5020208a415d4679889a051a26ac67918ee2dbc0a3867109a919e65b7814712da1bdc3d686fb0dee471c426878f0cf23f5463e85db00ee2ac463846f798ae1bdc9a68aae8df730e41e38673051e4c1237bc6f7260a2bc43368c7c8def0a5458846f383ce442a33bc677109a471c43791c118b519de1c294f324f649f43798677120e568406786b90c66181233bd255285230bc54a86cf0cee21aa379d4f30de6471c41889e12a2a30aa379cc33285231b2144c29d0511023e1e9808e807f334c6fc844b007e37aa369c1430b751aae9fa8f5c8cb306ecadb90608cab260c5de464b8a7648ca152c2a502d9072e0e5833c8c570f4c3f0461194be4d345b345b9801649f41538a5b03d6539ca2382471e3e166c00b94c08b4f4d342a4843314ed161e7b08bd08a6f4f7c68c891d263e243228cd0dd0c410216042860489ab3cf458844ab854e296a244cae715c651dc5634429a2064242213c2d70a9a15742fd40018002496a1fbc0012aa50efe0008700876b000429b43af800245c215dc00105750eb60008cde873f000437f401580020052068c00101a10e760008728872b00048cd436980021da21abc00123690c9665981cb00950c8e7fe95ad20110c8627b82b5864651dc4de408f811e051a158c4dd0d3e1152152c1c108390a460a590a5072d09be5fb95ee840f1b5425540f594b60a3c61f80f5190506665b0947718b9058e36f884d0f1e46fc53f934d17c1048e36f884d0f1e46fc5fc942917a9046e07f87a10ca903d633593048123107c2138638807f0004114820701ea333401f809106be169c8bd40bb829e048ca0f80aa8123452c388871d241642da047cbb7026e2c52045c5011fc5017617c88172659012e0258a3b0116023c51b86690122017437387b70f2e4c3c4fa888104da0e1415282b4811f012c0478a1b280e13dc063940704c2122413a923724fa09a4a20819912ba0eba047c08f1466012c51d866b091e211c40190891459022e0258a3b13d6022c04e816304d9022e0258a3b13d619b437387b70235012e045826d0096286c05d831500b20b8c4f586730dce1e0c93e8a372a8a276205dc08b04da012c50d8147017619bc3398a3729e627aa05dc6cf011e518c519408b8096286c05d8a370cde0a949ff404b811609b40478a330522176c98b8025138609bc0258a268523022c136808f14660a444e181d92a9628b2148c08b04da28dc44089eb1eea19c49ff408b811e28cc0458af1146e0a4417c89eb1eea19c41588385056b023c519955b195e1b9c42381410f2e200c7079486856327d43699462852328dc44f808b01f227ac18a8147094a276207cd4070d55022e07c8a27011e28cc04589eb04de28dc7ba82898ce2218a137d2370bb649f498b860512ba0664436826109ee0eba045c059028e022c11bd483219503e64e1814b011e28cc9fb87f10f6e1e5c1cc828f211a03e44f540c787b6031a0b1c2b513b1041e0a080fe81f30a544ec408f811e09b40058a1b01f2041c4f586730dce1edc085811b89ee475c4ec410b95e20272083c08f04da002c07c889f03021c4c0058a1b030228ec335829081f3023c136800b143628dc33780f913d6041c4e18831107a202c3f690ab144e14e45e6829b24b1041e005858900b903e651b808f04da002c50d829d01f20e4c1cc837302822d6414e8f6b108202aa07cc00b143619bc86a408f93b20ddc9b289eb011e286c44089c3033e21dc137408f811e19ac3378a3b017628da063c16304c213dc28c40bb95e2024627b94811459023e1bb9365124a27aa046c2f9081a2112045c4f7081502261ce94b510164c1a033c2690ab5017650d8a37147601740338a2680bb28dc51d8669147628b402e899f046d019e1528d2a80474ff48428146801b305447e40098b4e19fc1cf4001875a22e400091c707590006006800106421e8c08d8023051e00246fb872480130c84000800d00461e8c71d800880471e8c71d87fd0f1e046c046809107261acc1b485851229003600087a31c760eb419087fd011a024400689130b0e060c48a400d8f4638ec00083ad051e0f1c39280098536230a000c3210ffa1e3c3bf808d0122192c000800d051e0e641c981410d664d1400486f70b0a250a004c08d0122)) (q (ReplayFast.packedGroup 6 0x367c0b180410c8218ec8b585990ada33240f98e350c4248342668b52827f1a7c09f41cb88ee3a8c106413f81a61f6c6ed410598a230f44398c0e81a735dc2c840c5a42e35dc9a740438c76010404382a10eb61cb40b1864107a6050c00381850086464c3be9217213e1b4c78693991e0e4b9c06284671e11010e0438163028618ec02082a10eb61cb41e98007030a01e4151830d01a60d4c02184050486083481940d3861a0cbc1838efd19d63c1c01e80d280870f4c320863b0086450436992e7083a0312021c1430c76051c1e980070b8606143208db519d63c1c02180d31dfa1a8c28b80c50da5034e3a482db08da073478e8a4a80f318ec020808705421d6c39681630546190403c80d901ae036c1b784b701a60f4c0a18405000e183c0c2832d0da6464c8ce813e81a701e406d80d701b2034c3ad8041010e17fc15186410c760e14230810503ee0cb4183877d021a27cc1fa872329de425c0178933039507de082807901b618ec320808701a60a84230804102c612dc871836f0d261d6c396828f06660fac0c482230cee1a7c142909f03ee41dc76b8ded20ae0844833428589d630544694223810e17fc15182a10c760104396830d25a6192c2ab83bb126609841424189870a0a842b6857325a6192c7808518820b1a7c043863b00820a843ad872d28d253bc1e283db032a01e406b849b0546183c19680db0c82034c230839b02c612dc871828f061a01342b68677020a427c0c481f7a7fa134c56541899caa3cbc6f692bf1d3104160b68ef280f318ec020808705421d6c39681630c821f6c03c80dd01d6423c25b86d307f6009c1128dad0c4101e602080870eb61f6c1a98641242e18ec150872d02c60a8c131807907a6050c20280070c1e04140c28329027f33ac77e82db027d01e602080870eb61f6c1a9869302c6190431d927b01de16bc106807906521a8c3918511005e117a03cc69f010e058c2ff927b05420e142d7820d00821d6c3ed835301de0e6c1318641242e1a4c31d872d051e1444227845f0d721b1401781f728d2032c1dd8ddb1f92240460a94cf275e050403c4163a9e60104043828f0c8218ec3ad8163028e06245ee8bcf150e5224405880d0f1e1fdc1c986b317e656bc89f41898d9e32ecab2867505c623ea0b1c75b010e01041478641026f471c42a880f109a1e3c8df813718520a5a09bc13714f2516c5e941379eb65224063c5a314f901a636787e91975010604393a10082021c2ff91fa8083031c043828f026e01a4a0382a10546190431d86c702c6369435592c529162e344368f691b3e31942b6948b0282062459992b10446166c2c884a1008256ac6f19299251d01060a08261144a11240204223a38e215440785bf21f6091c28995ab07b60cf20b1c0c70d8e021c14791c7109a1e3c03494071096426c3fe82231e4a46fc1c9839902c61acc7a185a12596191c2bf4223851e3dc422c4069826e031c8e3884d0f1e501c25e8087051e190431d85ed00160e141a783bf242e01a4111856d056215ca111c5af04460e640a082e507b651b451442e5870a56540ea95ab29c9088e6b8901d20e6415c79780fb07b610540ca94a508da11a426f40c7826e501c04382a10c8218ec111800b070a031c1a08281069e15b41df85af27fa485c0348f2f1ae23e742a082db1fbe0db48e88bd6844718ec0a3864104462f3c602887317e50a4636784068447021c14794070c76051c3208223237e1e4c414955f04a22b1455981190ba21b5430c4223810e0a3c8df878f0f62102c31d8147280e021c147830d0a8209442be4137a80e021c147863b1ad20f4c0038223026e050c0c28d6d2abe2e3a09bc223026e18ec2148086826f190404382a3044604dca03828f0d921b7c42693df12520a4488e857305dd0a463c791bf14c64d345c34137a80e021c03b82230c7635a41e98007051e051c98d8291026e0dd417242918c76501c0438d6907a6001c0c2807727be088c2ff8641223a0df413080850ac625745cf422384464f7c52c422384460dcc00580870c7635a41e98007280e0a3c0a181472636031c09b94a7056104de1b5813714ea0a445d6436b94960a4458642238016021c31d8d6907a6001ca0382a30c821bc452c8143030a031c0ca8341069e088c3ef94ef19920dac1dfc52509b90dae90b82630649088e37880d701d6088c348921700d2535c78a8ceb1e0e3c2c77e84f5007a0efa1a7c00b0516083424f8b770b610d0600582b118920832063c0c7246e0a2c2a14185830a1502146c43f051901a66f1943d00d2098c9f78dc8863b0dbc9bf4087915a190431d86051b22021c320877d0c760d0426d86a102d605b4087831d115d0d062a18086863b4f6c198416b8ae605ac2b642d995264df414b41bf837e3b940e08926841719ac6c78c26839b2c0c3358b22810f190431d869f0d261a841988025066e4f6c3be83c71af6051c04381cd0416349c18e825106d5082eadb854103760b6418e8f22839b22bc32c4185828e0ae41288a74827f17d47f4403f8d364c6415082a3281600fc5a790931ed218847728d29030a04fcad291f3078900fe150830d28161a4c01f8385039a151498c92d30c4234a41ed811d030a054c01395a52a4606548a48455027e50f42819217169e1f6c8f98341177e043a0e6c03f0d260f6c0e68b4f29e6) (ReplayFast.packedGroup 6 0x4ec6109087052d06165ca813b1842043c2d082d680cb010c943806482cf2f3c09d8c2102ce2a4c0b7c1d90849059e012841302de059c607416f82de2d4409d8413030a06245494185979e308414b8d3110263fda0b7cbcf0f66043a09dc16f16a215dc49e818503fe068c2098671053a069c1ee800b03d602746168137027606a429c91f4835320f43f686e70f2e104c49c8c130f4a48f47e68eaf0b9e1734090814d03be1d441cf41a782de2d440d18413053a2f3c8df878f0f623e3c08741a3804a06160b78b51021e0a545498363064e497c607800b179d05be0c28c0f02de068c012841302cf19bc0b341a382de2f3c1bb8a930346069c0218d5f04a243820d3c16f030a303c5498bcf0826067c69241a382de06146078a93179e309c335825c82cf2f3c0b393fe82df068c61381a703d653042cd8185181e19ac418886f22622e541c2816e834f309c0068413030a303c3358a93107a1fb48558c1322d6166c0b783850c2d068e0c28c0f0302104c3378059028e210c40e923b021d06264408bce830b002c5e78297110210820b7c16f019e0b620b7c2970d8214ac2cd85af0a72162c609816f265a003400584132976303a0b7cbcf08420ddc01284230825059e14d810e82c708bc2b08356827f440473d842a82771c84156413787163852091c5711375044e15381a6821b41d483f857b1db1041636686c92a724d3453840f1950a19b452740e181c2451453d8a7d14ee10cc38440e194f206cc54b40d38daa3452047c6751ded021e8e3884f107a01e41e3828f001a471c42a880f1096426c93e86c70586021c1a3945b0345021e0438bf128b62a12043c66b20f6258a03cc00d010e01e493e8147011e0a3ca8d81050cd6532c105408f86ee0a44a658790810f0034021927d010e4ffc1478606810f2fccac9870c80f330143358bdc80e3471c1e3884d051e1e3c41891bf07323d0c335858680cb00341e98043266900fe021893700ca03a41218241007e01e40a1927d059e01c203cd27d00ca03ac06e807908c21eec0178fb080f3010c0328691028e24dc07482cf0486090401f916907a601c61e786b70c01019601f800d008624dc89e85af288616dc94e80ed0a16143c8cc84d5059e008c35e86b716664ac41e78726808f13dc2e9403f8d7e008a006c043001a16bc005803f01c200342d7800b00864cdc01f84770b2e07cc02386bf0d6e18cc303404783e6010c30193190c4100fe99b935f27810036021800d0c01008e0218600801b083435e86bf0d6e17742ec86f1001a0fc41f782f1004600fc7d881f303da0b1411293fb008e0194196928f0b750196a8d803f80461afc00683ef05e217642ee86b70d7a0b1401f804782860894005816f078d00fe02189371f46051c22f8065259e0f3c9fe83d3011e553c30b40238d7e00341f886f10de500360118bf701d6036c35f86f10d7a08340218591001a140c2868047004a098c01f93fd05b241b483f856d0102156201fc0430cea01c403c856d253e115401f407980865482038c57308024ff427b8f2e808f2fdc02186070a1a140c06d80ed0bb2177435b93c9090e01c492281c92529003635e820d0b22008c2ec8043001a13fc353835d05664ff420487af213640aa006c6bd0b222fdc06d8043126e1444352851f0a3a00945a780c30c0e1afc3788043242e0032011c6bf0de2176435b86bd041a010c49b84f921ae164402391ff0d4e008c1fc93e727f6043408983370666030c006c18917ca0032011c1430045011e27c86f101ae0fec11e802385aa008a021c163010e0a3c31d830d0eb6010c0238d6907a6050c003814700be06146b686cf171e03c456b404780861d6c0b18041010e0a3c320863b00f2011c24680d3028e048c3c9878f10561ec409b8291224a2b1209bcc0503de2f72091d1bf180a513c5ee40d3891a0a3c8e3884d0f1e1fac3fe8393237e1acc35686e101a650bc09140d3830640a42d3858680f301e4a7483770a6d01e60a38923052226a2023c0d30eb6021c021816300820a8c14786410c761b041b983891ed208cc70b927108c201e407680db01d650f43cf813709e21f6c90b951129d2065409d839b028e041488383ab02ce40fc3c285450382011c53940d38eb6021c021816300820a3c320863b01a616bc09f81371ff640440d49145028e041426293fe835306a48e38f251096131484d8bdb20aa2f6209bc13727f904fe069875b010e010c14786410c760f6c09f845f08c20edc06d943d242e059c0e581c10d69011e02382ed023e1cf431187350e2a053c64a82af26ae36a20e5c4610f3e16bc2768141207e06fe63293fc82cf15b40b3413f80861d6c0b18041010e0a84320869f037e15b409f816d04361df490b80d906160cca0dfc69f010e0f6c02082a105461904969864b0aae06fc02640d380861d6c0b18041010e17fc15082a30c8218ec6cf8e9500f22d4c355856d027e034c847929d24a5034e069921702d904fe14b8421213254b442a8349018b203ca2d407988be49c4230802f2019010e0b180870bfe0a8415186410c7601e4021927b070a3a540e580c507624b3c9628b52818b021c0b1807900860e142ff927b05460a840e5863b0c82367c0628e950eb6010409f81cd24e23a8c5a9943d0a0205bc355841d077619dc2b681d32525073604382a30542))))) (q (q (q (ReplayFast.packedGroup 6 0x8042c242979e32455c2ed93df289636648f185511f120392148c08d07ae15cc24a428584764a1c0a1427980ca08ea129c77d08390906204830f07bd08ee226819684474d14007419798f20dd48e390ff10fa4f944258857032e426c3cc887d125201141ba86cd074a1edc87f909d1e3e4f9415d840921ea13ec19f82290c160af40808395076a094a0c0d3df1b060602108d5ef0476164a0f6c1b32351066610e8a57066503fe17c83ef196e2fdc1ac8d72817706cc166400f81fe084405d800f02862bc41204133851e394a07fc0bb089a003e00780ff0cda0a4207fc00f01760844111819901fe2fd4a0381ec81ff06641088133001e191405d91c7109a1e3c8df9133051e050476d83c701fd088e0998211001e191405d83dd070a0a4433481ed069e077605c8353070a49ec95092b3285a17940f183fb0c5906660079467017504ce55a80ba81a32dac8a3400f8176471c42b87b71096426c4298829109a1e8c1cd86c7042207fc09981990446239459f9447081210048a38229067e040427d80d1073a1ddc3a6800f04f207741f042238176471c09981990422088c57894770509088e0998b18833304cc108809d0422088c09980bb15e2066414b80bb28ee471c42b87b7162d0a5e1088af116ea02ec3748b57042249ec05d86c70802379c33a8247262a4ecc77d8ab72439088e09980bb229a088a148cf250175088e14881330176471c1118284852308444c387ac850b21343c78b7517ea55b48df83770395088e93d82110f5a090405d41338176088c0998241a78a31ba099c2110266088c05d8021048209cc14280b91a0e061449881670ae602e40c2893102ce341ca07808d239e46ac2f2864307661a745364285842222045fc4273a81e0a42120c0bb238e212c84d900b238230d2099c2110482088c1398285281e04cc148c0f9070a0d3c7d541338176471c42687eb0f1e2064363821117c204cc37089f10d66490a142c2111302320c07c8bf484e7090411180bb238e2134142829104e650546214291a82a2f52139c5a904e602ea142c0bb19062fd42d4827385f246dc8ea40d187be0f8c3588383070207743a98751100e0da4068868300c21862120c0bb042208be8e3884d045b1e8c3c781a6844702ec8e3884d0422501c02183c7051e08cc3c791bf250e2fe2103d1c710ae1edc425909b109a1e8c5ad910f288e451c2048401045a0d0c08084fb0eed03fe05d82111906471c64b9145109a050414787a301fe50a461f40bb844632141828207188a088c64280bb086a19bc91e84c31a4902ee1038c450446321433793ff17f602ec6448223190a02341038c450cde08446578d2b028231842ad827327fa44a205dc0bb040e31141118c850cde0be42d4899b23a902ee1038c45044632143378989042207fc5bd829d284232bc358837906f648f4217843908760e7c39c93fd225202ea111c223045e08cea79800c845f088c1038c4517f608bc3358c89008614cc42d8d5e845f2fec49282238422042c10383d117f6088c0a394912581088e5bd8211004a45549a48c88840f081c5fd8211044622045bd4223840e2fec3d98b1a840f263c1089407190a08bc07c8b7b0ce20a7432a820718c2211ca1087ef0d6650e404682230a460892103c211131e501c642822f01f22dec338829d0caa0e1409d83fb07f251648ae941303fa11442f483150cc611d40a3867518ea02bc1038d07011908be108898f045e027488d809d01720d4c00f94b50d4a1474a2c942d03c60bec9c3821f2552537ca7f422fa6f60272112c38527ce0fbc1f882ff03c603ba111c51b2405046e08d831e843710dc04641cb90ae1edc42687a3248d04ae0e5812a842308448e3884b21361b948e08aaa82ff003438f817f04ea056c024421195720944a408c74841731348e341f7879a3eea0f7c6412a36148498b941d0bb636fc27241ed8c8a3c943358b5717aa003461f41df9a9a2a6207acf250956471c427905314b60e1407a9051265a0fec20c40f5858203d203dc5e9005a0c041c5813700f6224a0ecc39b22b2293454641d3a79e55d42e241d189d212fc20a9540839b143492e40cf8a72033a044c5a10111046e0a0811a8337050472c41719a123ba40cd8e70824b1684092412b90621b9c43782ba824b14bc49d400185361b3c2fd82b906ea00042a69261084e05c443f86810cfe065c09583ac80030dd436785c9277254ec437887110ee0a7c149878f107e1e7441387b70c2a5014092933d0816106c0cb855f044e00020e5c6e70f2e20c4437879b0d9e17243bc9509280a4cf48989213216e0494340867f032e15741d641b3815a02cc828838527ce4cb48fe81e7243906a60e884550ae50236208808c834f24aca2340f985f203e20c4c52f0b4236320c2c36d223d059e0ac8ee082770fc41f791c303c6193a087c043250d02360c28167070a04ec61081891526043c0d384130b42023418b8c26811b016446e808c834f059c0c2838502763084006805907821684046410f96a20624549825102763084087829523ae36bc3d887b5181e1e3c3fe880f1f664324359851303472e24a174189827630840c48b51004a104c338829d28421ab4a31418982ce24f40c482f929e603e4209810f20b6303a0c4c13b1842059c613800d082619a42d08847100606244b58cf28313) (q (ReplayFast.packedGroup 6 0x482485340119a32088496f8a5106020042042c523229e02d4aa4821f03c60992024c0471a3200f40aa815d0092473c2f580331a0e02e404e84a722ba4874a56404982ba3464013803100924b7c1808067897204da024c0b9042a04dc04e4047807a16bc00780271a32011c9fe8067010a15ac89b815b2062154c51a852b009212342bf8803108e01ec647408587b213dc1308f1080cf009c03281ee808f009c2268d19007a003c913848d028601ec9a4903103b226f49e88bb080831ff487d851309ba12342bf90870d662ab46e88a2a807b2db486f80270082002c023803c80a309341b08a74808f360480c4041a6f6267c6858269268a2db401390df0142341c09c82172106050c1ec83ff0ba603a473b861305d60c640b98fa719020b9c5b9403d82860f6402340278a42009a01dcab3056e2fca013c03b1a32139405f94b5246a009c60880e7090e09a405b84dd008200f4026951f028204e409683db04c2534402884a10016420c08280e915f901462d78e7f27fa21ec5658f41296100f605f803b09ca48d40138c1101ce121c13484dd296a196c9a2865b005a48dc05b923507b60984659818d01d612ec2ba86932355009e013803b09ca02dc26e8d19296a02fc91b817d007a178418d9400807b0bbc91a90e90976121c0758509010a00f42ac92d9009900f62a883db29a6187496640278076139405880b71a321374a5a80bf268a14e472884a11c4a00cc01383db020a0b2a01dc03b1ca24d1468392270942460405f9235133e09a487e853902721f5c8f5908304220f6c649403b817e119401d803d00ce040c683922721d212ec79d848720d6036c134863f054e0384028855104ce055407640e1817e00ec9138103097603ac042855901c20f6c7d041038d6a341c9da82690a76007c017802b00ce00f401d80bf08ca489c70990e90552121c31f80ed87b643a424691810282057c04e86a10b5e03b41de8d27068a122464b93fc81db16bc0768e7f02ee21ec0df8fdb118903b62d782a727fa167c0b8403d8d2600f2033c0bf00cd00f605f803d00cf48d4683403d8076121c8749226807700f426e84a7017e139491a8d190076154c2ac80512086039c243869311b2198c09683db08f900ee01e84dd094e02fc27292350d7a198c01d8551020500ee05f84e51a3200ec029804d04f6255201dc4e50d7a00f43318d1909ba129c0be84a30c8a181403380bf08ca19142729235007a098419083db0d3600ea033c6bd00ce1ae405f84e5246a34642328523282601349418f4707b60b1c0ba825500773be47718ceb00763bf201ec03d0ab214f435c84dd1a32128c05f80ed009a374c08e812707b604f2093c303164a04fa08ed3e7220103b61418954807b137432f865d1a321394253817d094602fc91a805101da154c82186c301ce121c09380bf22c202140288269230248d42a284bd08ca47940af8605023a0f6c19094d1007a3c22093c5af0d8a4f6c8c08141017e48d468c84650a4608948f286050d420f6c6938489068a331c9fe40ed89ca02fc91a8551182218fc24540bf8ad6453c89b81530aa6056c35c86bd0d8203b4a4790ad0a42139426e80bf05fa197417b876322c2417c1888c10817f03b429084e5226e056c2b593b50aa6054c8a788d9017e1d8c081ce01039a122a05fc0ed062a02fa076c52101da453c2b58d070992317a076c56b229e154c36093b5226e437c78081030a42137460884bb037a069407680eb050d040e2b590df1a324f0c2a986c10d7a1ae41648309244d02fe8a7913702a6437c2b593b50aa61b0478081fb02b606541cd84bd032606f40d291ef203e3b247fc8e7d1e1e430c23c822b024e05e480a90050e8a040c05f41938a4230420bec6c124563da2073c46f292900f6675803d1cca0e6c8bc87bd0e76039c2d78e7e820b14e489e82111a064a8c0fa40e18516489a042d195031a14f42ac4083a4f6414417c83a1219a2cd201ac08d09ba434c15240238c7a276a00dc23b0bb6008c11d81a1004a006c03b800f010618ec08286df0bb605f4042823b010618ec6fb9157164e0684012801b00ee003c04681050dbe2154407884b2136214c414884d0ffa1e3c25e85db03c24b2c662939b15622464340867508ce11b435788fb265218648f191e5091a017c01a804f193a219499140858476020c31d81a1004a006c03b800f020a1b7c425909b109a1ff43f5878f010a175433a9329091a42240e74085a596003a041d2870475006e11d83c70bb60234943927d0086455c5938201047649f41e385db03424a1c0219157164e006c0128aa1011a15b40418193010a0f5c24a4083847649f40d086dd0ada0f1c943804322ae2c9c01280c115420a3c9ef808d0d123e24027909f010638748f180d724de06741fe8405067603820c9d287011a23ec99491e3095e013c0b6908f233a064a0d0c23b011a09e4142863b0286176c3029157164e0684101944b1072478c13f8fb50acd080e8ab85db268a08062b391e3009e06bc1e9841c835f1a543989328834308ec0a182850c7609e42ed860522ae2c9c14786c7004a023403b886d001e0a4436e82970ab6156429586df109a1e3c3fe81af23ca13942718513091a080456581a08403003c2c281d70732080c10281c7193106be2d7800f24de03942468695035e11ac58e8cc11596) (ReplayFast.packedGroup 6 0x17b409f877519560a6cac180bb016104fe0738081027e04f42f691c7109a4f1c2b6808d20b21a8434f8643066e3f4c82788590a2a356416e8af8827f04f404691c7109a1fac40c843701d604fc2b69058827f039c2f6839b061a1a8434f8643066e21642b68fd30092356431282dd030e3e4209ecf250cd20414073808114b603b4334866f027a04fc580858915b504fe073808114b6526c8e388570f6e21343c7829b286e0e4c0a0837318c656344979177027e06ac8d58ac11a9d04fe5ed92ff160104f6073808107b604f4374813f236e0cdc91a856f1a7d04fe96b89ca827b0f6c0738081238e213c426813d0c7e1a8419b8331246a4f6c693900b15f104f67aa883d282a17cc24e8af8827346fc5ec40eb886e195a058d1c7109a02049e38437103204a441a93c68103039c12c91c7109a21543f5880f027e023408380eb070a0204005834f001e0774a4b88310cd24254553408181ce03ac0838259010251cc05c8138810303ac8e3884d01ce02047db942d051e0bc40cd86368103039c075825924f6041c8e3884d01020a3c31b81410d6a4d142ac92df0a7a02dc2c7408181ce03ac12c838524f604fc19b8331016e02c417a9093009a154c0408c59011a062c9bb81c125760c8c34f841c82730e1493d9473016e02c419583f5154a04e46dd84dd0ab204f44f94139870a22d4552945881d7519c0758107238e21343c780e7061a2fc44b791bf0526081a075c0eb0cd254b2075c107238e21343c78139238e21343f5813f011a4c8407581070f1e05040ab91bf02b5055e0a08157020e039c147829b1db629220add34517cd055e8e3884d0fd604fc0469321020e1e3c42b85ed1e4a519c0ad8157028244cca1b8f4482b7067c5f34157a68a03ae8e3884d0f1e212c0078157237e056c07585f12a59056e0ab91c7109a1e3c8df829b020e519c589415782ae0a6c083946715c9055e8e3884d020e003c40c81292a2a2fc2026cd190099055605c94731f6d054e22f90d324a1020e93d805905f20e840418b851a5a053625186870a3a144209fc153238e21343c78521027e43f41c986b3001e471c42687fd034504fe008829b027e471c42b87b7029a4494522415382a604fc00891c7109a1e3c40c8129237e18dc7a1800b238e4e8c09f8011238e21343f5878f159600ec6294153827e00448e3884d109e0a6c0a986691079054e58582e9149105368e3884d027e20c42f986690536039c14788570f6e21343f5878f05d23e4c52483910396423451f413fa6f6039a09ece51259e128411e41398c6e44cc14d8ae4825b06ac72541278b22003a08ecd03001d03ae3658d0081cf039c45c878f238e0474a3b8f250cd203ac5a1411d820e51dc45c80e7023a505459c411d8c8a0412083d47905a2003a082d1c711721e3c1bb91bf25fe072a075c377237e32ac0e540e78bda039ca3b8f2501d60414007866f238e2154407800b03be2ed44458b54820b0ad48e38855101e2462075cf2501d603b6a3c800e81d7039c2f68d0b28922ed2073c0e70ca6296c005914c81cf03ac07385ed28ee471c79288eb1a16003ca8a8b5e81d7056499d844d013a4d141c285af048a03ac35a813b07f25164a0981fd08a200b42f487fb1756128c0578ee081d7471c427800f28ee20f4337951516a9039e07391c710aa203ca3b86e901d603b4081cd230b420282076d1c710ae1edc42a880f109a1fac2f681911e4a23dc005800f292e53142ea81d1273503ae9a68a5281cf539c04e91c710ae1edc0739479001e07ac0f48c2d026e00cc0ab8c6281cf11348e3884d0ffa1faca73876f001e525c04685212826457452883fb01ce04dc019847b156e1af412d8dde81cf075c0f383eb19724b52070c66f15a1036e11a8e931945030e19980c30431014606d8051001e31ec71886d10dde21dc3db840b0812091c08080e1225a012a028c05101b731ec55f948080a331ec06d91c10b462f0443783751c5a1e3c3d18247280a0504a3f8bff00a20f8205fc3850b124cb40d9800f03ae46a405f914281b731ec8e088770f6e036c8968a3681b731ec8e088770f6e21bc3d1840b048e036c5ff805116b5036e63d91c110ee1edc2058257048e036c00780e198f614d48e0886f0ffa168caa5908703ae448c63d91c110ea203c43787eb0b46319c43387f9029a152412585bc81b731ec06d83fb238221dc3db81eb18c6420c0a0886681b70e146a283f10df2003a05fc7b10f5e1ff484d95310b010286005800e810b14bc397405197fe1e3c6899132809305b4242808c808f4d14020cab1001d00f68df9133051e041a01dd0711e49009e82a8a828023009c0248085031e004401d941d08861b7413483d904c2050c2ed9287090232cca2591048077009c008844d2a9a012401e8085001e011c371804110990046042804b004e0124008803d001e489c246803b27a201448e44085810a44dc2b58049004e341c3b1918122c218aa042c521004e00f468c903127ae011c008808523560ffc2d786932089021626e8027007a346481893d7008e16bc89b856b0aa64ed400884bb21d2169470081bd1fdd01260248d190f29012601e8011004e453c2d7804707fe0122023c04727f901261ec8fee808f113443d4011807a011c02485231a32009c2ac86b50d7a14f4042804d002202e404e8a51026e))) (q (ReplayFast.packedGroup 6 0xa3c8e3884d0f1e0e64038801b2692006200dd56b0282296c8ab8019002a023400d8b270ada021c8f1804f009245040ea8b96810f00647f680e480e30a3c00a801922ae4d245938183269202348ab85db0ace2dac2d791e30c02013c0d7846a802b49f40048015032d010624684a9001e21ec6a340298bc2523c06c80e905fe1a3a00ad1c7002a006434290f902ad005600a8385238e21343d1878f24fa002401482a714b620c40d385468053006400a804100520e1418a82f32ad23fc400a802906e6471c426878f0d424d1c03840298032494434280150db617841d480288083006400a92510d0a49e41b986c1238e21343c786db268e296c02083a9125a0244350904301660cda020c6db008201c600c92510d0a49e400a8389070e296c19b80ad01663da46a7841f095a420429482530119010600c83150d0a49e493e921f0d420cac52d917504d608740f291fe805324b431c863f21a5005600a927d00321b6c2f086c30a56471c02080290c7e16e453440298b72456a00ac0190bc21b6c361852b238e49f4014807100823c7c00a80cd05f245f200ac0190bc21b6c361852b238e21343f5878f109649f43048645008e002436385a318aa25a45f68c370a96152414c90db028a451421682710bae0052020c84d0ffa002402040718bc21b6c361852b238e21343fe8009281201060079251091a21ec2bf402980520062015c2f70996116a014c5e10db61b0c29591c725b60102013c011008606a200cc0a11e4a0064014802b008e01c402180b10142006401491c71096426c0438093150a49f40638026812700a404391c710aa203c9a6825126822f7a043c0a11e4a0064014802b238e21343c791bf051e011c03880430c0d01c68e3884d0f1e07bc03880872ada46fc308828f258231347908a5c810f03c49a68b3b0cda2f9a038d1c7109a1e3c13a814107320a3c19a402ba38e21343c7808709a203ac038402980323c940508047001a00a401588bb02963f1c3368673153900ae00691c710ae1edc425909b0016003c93e80e11f1e297c6e78a5c8053028400680191e4a471c42a880f0052002c0bf800f212a29543368aa68053050c1c280a1001a006479291c7078e23849ba8f19005202340538855101e131c0078f5b1a46545454b4029a83a4c5c8a486b707b60f2200cc0a10032003404e401981423c948e3884d0f1e0064a0380ed078e33dc814401981421d6c0128f25238e21343c78019005200ac1e38cf709a100aea8d86010a424c6478c85df282600ca014c0a11e4a00642a2875b004a050c8e3884d0ffa13547d8800f1b1230043bd847a80331d6c01291c7109a1fac04a8029012e006401580930132037406f8e03250a23846c4803f08824fb40078ff127ee04340e3952881db27043d640b1802206a2053c0a70142004429c85530ab200d60b5857310da115434f8034814f02841e3828f0305028637280a1238e212c84d80091e25028605091c71096426c9dd800f03d64cc4a6040a1a38e213405080a7051e02c48e3884d0f1e0e640a09361048e4e9a058c0b11061029e8e3884d001203b4418822f014d03b605091b71f6d02c60049145014f257c5fe40a1813a471c0048047239a02845fe866d168102868e3884d0f461e3c004956d06ee2df405383de808f02c402380a101da060400640ed81620284023800d001e16848a9834c81c3471c42a880f109a1ff43f58afa8143011c07094790141039e3fe880f0311038605880470216038451e8a1d1485038605880e1078e0a3c79280e7269a060c56640e7801e16848e38f6510a903868e38855101e040c02340b1801202c2023c009008e02c68e3884b2136470458740478162038407391c7109a1e3c076828f073205041c986b301d628fc42a880f011a011ca448ada808f09d4306804681db039c070833881d746fc14781f681cf038404680b1238e21540738a450ff2291a073c0b10416039a070c0b101c2039c8e3884d0f1e551c8df40e7947e4d3456e40e1816200441e391c7051e213442a8c6503061e3c3fe880f001e46fc51f83e515bd02c6a038025078e0a3c32091c7109a1e3c8df8adb0d8e1b84335928715c9020629c853b0d7a16cc33d4009a38e2134a0a800880774ddc82140218282088a004c0210c8a04140048081278a2f4a010d1c71096426c04094672b35002601d8143238e212c84d8081001217b40708f1f0162166c705930301ea00840bb40e19e3e166c10640b1a78a30ea01dc0810012039c22684010cea46ac076838524f6192402e84d714b5002622680b1027e17b400492f901d50026363808101620a3c8e3884d103204fc070812901ce215c3db8855101e1fac3c7815b00760e4c9e38a9d11520dec1bc843d086201640c88a9b0e0e10042058009067e09241d7415ba38e21343c791bf0b0d03ae36391c7109a206414780e10252215c3db8855101e1ff43f5878f0102039c0ad819101d64b5c8df8393278e18dc136890917b60dcc1bd8379087a10c40a08015073e1f9c3a881d30bc6091c00791772b1a0884a4e957f065a2e9a0add1c7109a215c3db86370282318c0abd3bb001d04fe8e3884d103202c4147812901ce0204a0a91c7109a1e3c42b8c31237e0e4c5e8837305f21034a3c8a95027b162400740b1827a0234073808114b6526c8e3884d0f1e) (q (ReplayFast.packedGroup 6 0x2c400594af002e3f0c1288abb01a1005e06380f50162002c00b94af02aa09cc147953f01b902c605880d51f86067c43b91c101a103560588881002d031e00180d10da219bc0c091a4802f06947e180c70032005c06a815704a2083ca0c814111da52ba06ac019034a3f0c063825101a9005e0d28fc3018e0064128801701ab083c0a0827502e24284068401784a2031c00c80f503b602341348181002e124200cc0d90032003c09a81b1018e05c40ab817f004a0354a8d8521028e139402986cf1c2646342cd86ef10ee1edc0d341b1954606c40dd800d1f86170405841bb83623f0c5518003224a0ba43d841b1826a006400780d909aa05f400588810161005e1b18016834f3e3c00b41a5818e027405887b3002d04d677880d080332a8c09a8019018e21748d881a5013a02c49ff8b3d216d006600c939f1f8500662bb896b003203d209acaa3026a05c40be808902ff2a8c7e1825102fe386c0684135834e15dca578aa3001a02c43c48fc3110203d409a80d0835f1b3c86581a99aba21ba0d3caa3018e069404e802501aa02c498b814706ee171c3678124834b3f0c0bf805184a2083a001c00300a1044e001811280f3000c03c41a3800656ba0d0c0030649012e001804a80eb000c03a419d8006187a04fc003013d066e0018318832f000c91c4193800606ea08cc00302310646001868a828f000c0a3418f8006167a0c6c0030e05062e00195b6830f000c4a3418380062cc20c0c003172505fe001927282fb000c45f417780061e920bac003116105ce00193fc82e3000c647416d800644520b5c0031cd5057e001959282b7000c36c4157800646e20a8c00312a5050e001897c827f000c4bb41398006316a094c003176d048e0018bf2821b000c619410780062e8a082c00316b9040e0018c3c81eb000c62840f18006253a075c003153d03860018a6081bb000c5e240d9800626a2068c003190103360018b68818f000c5c140c1800623ca058c003180902ae0018bdc814f000c5a240a180062e3a049c00317d102460018922810f000c59b408580062a1a03bc00315cd01c60018b0280df000c5b9406d80062c52035c00315a9015e0018ad6808f000c559404180062c3200dc00315510066001800f26c6021200bc003164500568c6800e802714e4007400380320054001400985e61a246b94003802600240018f1f0b462fb2001c8b9045a000a009c0190026005657880028027006c00b8013002a011c02082a707a6015c9ed8d271b6e120441b40578026006c02080170032000c1e982a7002a011c02b86c10d761afc44386630d2636da02bc3ef196e0fd41698bf706b2079c0f58a231a4e36dc6b9847f0c69010600c800329ce005c00d86fd00820bfc1b895e91f9e36c402383d30d423712020c01700361bf48b78371003236c4001804707de0fcc15386bf03d6198c33384750b6a1a5c34e8277022a0afa00dc0170006006417c801b06da32dc35f8fed25e5006e17c942d194e03cc2c4861a802f471c42687fd000649ec1c28019002a011c00d804127b60c0417f806b03d6547468283fb1e3e166c48f8595002e1c14257910d2532015c8f08d2680d7002443d8f1e8083471c42b87b7109a1ff40048019070a000c02383f503ae079c0f5800f080219d4331866511b21af4246930b25aa3e3c5b1401ba4f60e142c482f903664cb40078e092352075c8ff86870cca12349914013800607fc00a8019008e0024046801b0c8608ec8e3838524f6214c3b88013061a162417c80bb0366414414791a906ba0b7c170806f00da19144c5887b1f7a488c6f84013803608ec1c28019002a190c02382a700821adc2f4828100d6004c1e78aff06b606c479f406b803608ec1c280150006006402085e90502179c35e82a724f6190c023807126d601ac90e81fd08f6048a038cfed0032000c00d823b238e21343fe8385001219941fa848d03ae07ac007887b0b0501067f6801b04760e1400a8003008200741408019054e471c42687fd0c86011c00486610cc61234973806b2a3a0fc40078c4910f6075c84292fd18ed01ae00e936b0e561c1488687648083000c00c801b0476471c42687fd24f60e1400a864300123fb43308663091a0c04035936b00e21144019812300820542038c01b04760e1400a8643000600640048c2d095a484469a887b0762408a035d51d07e2003c43d8bae80370094001c01b0006471c425909b00122a02001c01900060be48e388570f6e100433a91ab2286475200dc019021e000e00182a714b6041c00c40038036011c14a801900d6471c426878f07261acc00185db15622e74007406b8006011c00d829500324f7c00a8a5b06ca01ac9a484d7011a478c8e380e5109a213c33a878f237e0e4c35880ab027239d45e9406b8006011c00d8295238e213c055815a8007011c00d8295238e214c3b880710006296c8ab8019002a011c1b182e100d601dc9a4808c80ef1194593856d250e130435180488007006c0238295238e21343c7839902824d140388a5b22ae006400a9349164e02342ed80c10036011c14a91c7109a1e3c1cc81410ace16bc8f1827d0c02013c0d7841d009211ac1ed81c71596000c9b58a1e80e3006400d85db0016003c0238295238e21343c783930d662ac400c401b803600648e3884b213601dc068401b94b6) (ReplayFast.packedGroup 6 0x1724024866f021a1b3c02a8589001e04942d08373017e03fa02ac19d074e03aa024c003062a051c2e4828f17750026005828f002e00340be805b001207ac878872105550026004845300910026005828f002e00340be805b006e00241fa80550166540a02dc00301da34ac02d4055801a0e2c1554049801e0034005817d006e0fd40eb817302b638ca005c00b006e00240248233270e50b4a0784530d4a01f2024c0490a42015404b800d281e002c6bc904d09de0a2c8248032812f015400b800d000619a401b807f93360cc202ac049006e4d24a078055063a299c1fd812d074101560249349281e00dc5c2800900aa1b0435d86bf070a0e34098866323fa4e643ee83592522015e1e981a080ab4d240058aa508320fd2024c0490466000a024c08d0016003c01b8049002e0c540a385c900aa015c031828f0bf2207c3f7949680c70c740418a6680af006c128840b0f6212740204055886e006c1288237081501263228062806f012401b832b05f20f9c1a792a080930be4006817d133600de17c8017006e023403f800d000605f42e5804901da10d49f440498092003c03f83eb0012015c10e404985f201fc006817d000600dc046801705ea0b8c00480970006005c1718055066e026c024811a812f52e4076407f806e023417c83eb00124e1c031c00b001e005c00680d5000619a441e87ed0006525c02dd39f0035015e17c83e705ea0fac1a880972b42241c05680b32982167474a82431c56141c2858b528093172c334848f071e10d43ec403785f20f9c01b8521069e137201bc2f9002e003400185cb0cd20fac1a8809705c600dc0248017129a4ce433a86a70a4e1bb4a60800f091e03b2024c03705f2005c00680030b9619a417a8351012e0b8c004805500920fec9fd80a50d4d012612f83d31b6e013a01bc2f9001a0bd400480370092015619682ab00aa030a024c0370c7e4f6c0a382f9002e0034001866905ea0fac1a8804907f61a441e98007009e0a6c69384791ead013e095805680930cdc059800d0006037c00b403785f20034012c003002e19a44348074801308d4004916f046a00241b6836f004a49ec07783c3048e515c11980370006005c3349212806f0e1493d82f903560c548d5932d23fa02ec332828103ce1adc90e804f09fa14141e58048804b0d2c004c2350012036c0048025046a000c91f9313285a0cc414791d5235605f4431400980120f6c004805b06660fac01b81b9043d016e02d83f9001200dca058025000608d405692990366084c05980b904ca005c01392850386071c17a806300fe122c06fc6930252166c625817280ff000c0bb932a80c74fec27f84eb0119016e1e98008806f502c11a8062804b08cc0218009046a01fc08b826504c606e40d69407281633a4012840307fe1e7c6ff8fb106aa50cc1d88213005e241c33e803f0c62118c0b99085028d002611a805b006e01fc021800881b7378c2014009801200dc11a8403262650b46f14009806e002411a8403262603cc6f14009800608d401b83ff111a100c989907d0f3e037c6f18331051e2f8c00b80f7235a002203fd23f0d4d00de11a940b006e018e6f18263287a042406d91a9051e005c0068be3000500de07e805b046a018c03f82652ade04248d4833307ce502c119802700fa35dc00b81ff041a538c007813508ca05cc80890171a823784249848f006e044203fd40b25522fdc0f6805b281608d412d823325522fdc1c2807d00c6005c013807f0266391c00781732022123c0b5903b021904d6001808d02ee3fd47fd8579091e3b3c08641338006502c2cd90cd0a1604a420e808c8253502c1888d1f028d01fe0bd820880c7502c02d823519a24aa45fb838500c601f607c834f2af5018e11a940b19a24aa411981c5036e016c2ad806300fa01fc094863f028e1a4c4088213250a4f6c8104129890601fe23c807e80c705dc7fc405b846a045c13282632816016c03181c501fa1bb48c88e47030503f611980fc80c708d408b826300b608cc03180fd86a20d4c19880f304264a5a031c235022e098c02d8233281633a49fd94590dda4644077840509ce0e6c031802705f21992031c11724ae02340bb8fc11fe63ffc7fd84951a720cfc67c90c501fa39e4717811f02c5016e02d8235048e100c989835506620a3c34f95892abe01da02dc235022e098ca058ce908064c4c3cf8355285a0cc48ce919300c611cc02d814682372b4c03840dd802e00640018669004e037207ad12904d103b60ce90a102050376778939f008d035600c8017000619a400581730b5e083426e85132375009e01380d501b3002c2d7820d1f55035601380190006004400b866901aa048c510880b01621dcc37a8159009503563349491023500f63c787a30079009e00b8019000619a40138ef1124a048a068d1c1282a21ba063c0ab0206041c2d1953f08ae04cc9724027804e005c00c80030cd2031c067c12b020d031e01380170032000c33480cf1aea031c06840cf804e006400180170cd2033c068c12b0251033e0638de51afe166c894804a818f005c0078173241d02c66ba800e804f006400b80030cd2172c77880170206210c42e882b222624940918385019e003c0b9816b071e4c742c14019804e03b403c4017802e3f0c128948101a1005e00b801901b21eb200bc0c701ea)))) (q (q (ReplayFast.packedGroup 6 0x8e403e80bb170a1f7402b404d9f721a1ca1f81ab23fe01348d4405985f2562a027c059028e000482886cf25da0e347dc8675017e42bca1f804f14ce359a027c1410d760dcc360828f1b320e5c03d878d0b424d72026c2f907de0e341f990af01ae02a47c5807b254d00ee086814b01d500c6097878b1e5a05a2016c0850296024a014d251002d007605f810b00130134001801d001200a4338815d28621684423880f1c66075c9ac872a803b02fc04e8031003a0024a73802d00761aec1c292a70bc20c5492886851136107c60f403b817e01340018671013a0074018800929ce00b415686510b42063c9288f53091a0f4c859852b007500c60a3804d000619c400486cf28c500b601680310bd2017200ec01d00530194001804f009900760088009017e027432880292576053400485a10ca2004405f94e7013a018c00e802d0bd204dc180805b03c612e445a84750d2602bc0b3920680c7004405f809d0052018ca7391cf23ea07f42b986bd0d8202d409d916502cd00a600880bf29ce02740028029062a494418084a7239e07f42b992a92181019e04c808a800f001c1c9405d80660c0446c86670a123f82026c0bf009a027404b806b15e221a4001404d817e019c1c2805d0a26030404e8af1009a504c8ae801103fa11442f484cb062a044c153828c809b02fc0268065001221bc073887480cf017428980bf00121684060809d15e2021c03f913102da21bc43a87fd101e019c0c4806480cf504c8ae81fd08a2019a02ec0bf01820274578800300121684051816d0186021c898887110ea209c40790c9048e095402593b321ee487402e86750d0a051c36b806a818702fc060809d15e2028c0b680cb0012168406140cb8a4a147411240c3817e0a9c0c780090ca23d8a051c0bf013a002403f838510ba426c88980a324a21b6c2f0848d0d8614aca1740a3a196051a03fc0bf15e201fc0014097817e2bc40b6407f8256021a038c18f21b1013e33880bf0012536442e886f222601c4027809c80e319c400486e70f2e210c3c0885d222653643fa829d130614bc1c28071242642dc86c8caf0726091c080835f087a10c40a0814502921ab41bc807f07ea075ca6d92d5045213cc38b83f7075e15a409f407f85c60fac9208df480e30e1400480bf03fe0fc41f781d705c601c40018671053a436474e885d1086536c21c843d08620d9c889878125aa37d404e84f301461914aa84071817e042a032c0bf019a010404e8af100ca000c252814680cb02fc0668009013a2bc49288003091a1684338829d0dce43bc859404f8b4253242a78e89091a3e7a004c07129ce02fc04e804f001201fc04b808b0a1e4542027c89b07ea0fcc35f93d4801302fc04e8065026e00243958fa5254e00cc1fa80151aee12d2004c0092452025a004c0bf013a4aa403281370106030c08a811700124a9c0198ea30029002606b80bf013a1c143908df7000605b402792850cba00240a385c9031e2eea004c31107b6063c004404f826e0fcc1f8865d0cbe1aec1c286a707b2013c8458625183d013e693804e818703bc0bd82351f1a003a032c06500f6022a05fc0bf0466000c06580170b96030c038817500020fc4360808b091a265a065c13d0187030c06582f900020fca065c0bf018608cc001801702ea0004a3480cb091e033a065c5cb132d030e0eb8233000602fc06185a1019605d401394db0219032e2d0800100b242bc7dc8147091a19d43678e052645030e11980030cde000406180171f7219d4375885c818708cc001866f2162123c991409780e2025a05fc0011112036205ec21b000502ee8268fe0816f0a2408240b38106025a046c447011902b6233808c814b11b4046409b88960232007c593001d025e2ca800e8117165c00740838952003a03fc4af001d01f60f8800e80f712c4007407583e6003a038c1eb001d019629f800e80c7179c22e405f812a022a02ed48f1df5016ea4790a680ab15cc8e74053a4fa068c0af83c10c9901368e0806e806f052c70d402f81d60674107401f84a20382006c0d30205002e21a808c801302343538f4f06fe062c3128d26800f0a7408240018012037401b8001062a051c005927b07f60e141fa94f303ae000c2e4800723520b341b791ff051e06ac332848d095e003c0b985831b7a1ffa003c03700120004003800b070a0fd41fc83fb24f606cc8078d0d065e014c00681f300ba33bc46c827b01961a4cac48074801b002401b8001000e002c93d81b3201e53cc1fc83fb2231002e01b80090002001c5fb939904de002c00f85890d1a0034259401f8fb6403a006c31504de1b749cc802f003e14ec2589211017a236464581730d2607e4811400b80122fdc01b8001000e0d4c1668cb70d7e0fa43338d0300ca0e8a003c315028e0044003806301060a3c03280030b922eea000c009006e00040088b8500c6001c041868d0132019407c807b00160d4c65b86c10b19002e03d8099016e00cc026812f047d001e1b793728003000493d838529e6000c33781030b4620cc05f80ea800300dc18a814707a60b4c003805f00ca000c33780710002041a004c03700160024a4d800d062a37dc0a3800300b619bc078810d00e2015400080bb020d0036006800b02fa016e01b800900fd012628a808c8013002c01b8009021e0c540a38003281e) (q (ReplayFast.packedGroup 6 0x1601480070012000c0158005001a048c0a3809b002202ac33781a301ea1c340af80810aa500ae0148009001a048c003800307fe0284015815903464704a9f886f051e505476d80aa80570f640cd8160800b00a40048003006e000c0148009008202ac4318007005202e400680110012024422280030cd2005c0c280050056059c02a4041805200240068123000e000c25e90c700822f342d5853501020142003c003051200a400481ff0006029c037837700c200342a2948108ae4704972849704920404437878f0f4650548df913316b6001c02281210022053c0468737226900a603480010052000c03580eb010a021e337892480d700a4035800300f3067c43b8d252382040a035c069000200a400180ab0cde21a403b4069805200c6018816d29ee3bc4036403182da4e7c0704029805200340088003006202b4035807900d2202c0c793c680f3000c338818f0bf901ae014881f101e206c0018cf500d301bca2d80e0806300a4006801100060a24037809b028e00c40b8818f10c500c60379251091a3f1404140298002003400880610062048c042809b011a00a40a3403180620034008844500061a7c34986a100d201ac97191d505c649a497287a325ee011a035c00d0022051c1e08119033e249412888770cd2038c3778097002d01a600083ff07a63fac0568fe480630004006801100c201a40a3806b0246021404680298002048c368830d005216ac37780c510e900a600681230da2000c03a8029007a00c400b848d0cd22f8c4dc91a5216e484c14985ad07a900a609186d10006166c65691a50cd200a203ac00d00260474045859b01064694334801680d71114034814700022cac36d8003124a19a472e801680d30004006801101360464091800d0c12000c0cf88770dce40ac334859b002e168401e4065800a00fa031cdf3013e1362028d0b5002d01060098bcc807f004c04193c1007b020c018403b80920632019c09b2a1900c60098126801f00cc03a800e805b004c018401b81d244ea00ac6e724261e5c3d5892a801b006c0168015001a21748d888310f620ddc9ff803b0482033201dc00d27fe211c3f7885d236220c43d8837721e60904037401b801a006c00e803c805b003401d80010079005600d801d002a024c1bb803b019a4d94020401580360074006802d10ba208c028803f0872000c021927d0c0e4a1c0a39491002e057c04883ed00290146a03937b017900fe49280aa805b006c006801d005a4ffc01ecef1024500b61478e27031d006e016801b007e003401e403f832e007c70d806e807b019402c401b805a033400d800d10621ec412891d7008100b60068001005a024c12e801a805b0004006883d0fda00ec0169355024500ee0068924806f0a6c03b400d806e00340b6803b0ce603340ab803d01c2065c03793550b46007c24c403d8bb600742fb8741014e0c54072828f011e051a01dc037001a055c0b685db020a00ec00e874103220a3c035403b806e0034082803b005d003601b803d001a005c0be866b02a2005601f8079002a442a006c0370002003403180aa801b01a40ff8645061a00dc0438051000619bc086803b05d200349e684170f620a4c14d824f0f0e1022006c37707260ba4ab2878d10de0b8c18a8861001a051a043c28f00d201f61bb83930f1e4bda034c03700d20144001866f021a01f40814069806e0a3c04380eb0cde000c2ed927d2aca01a40a34087806e018c08191c1290221bc123913880c719bc0878002807b00dc000803d015619bc3358003021e005a01ec03d006e0434337866b0006005c021927d1abe051c1479121219500f601b803c80a3010c6af403d8b420ddc01e80030cde108c081403d8a5e010c93e81af028d00de01b837700a2000c3348017007a051c18a925105c6123404183df0b421ea43d5880310ee54ca01ec6cf010e00dc1ee8051000619a400b86710112025c377886f10ee1e3c3d1803d0f6e018c934840908160a4c14d924e812f075c2cd85a10165022601b8377010e0f741f091b3265e1eac147814110ee3b6c8e08096810f00dc0438051000619a400b8671019a086c0449251028e17243678377102a01ba044c48d2966020a01bc051000619c404480cd006e029a044c051000619a400b80010126026404480b90106138a043c08700a2000c338809d014e033403e806e813b01440018671010e033401bc06f000619c400e8036810f0004043937b0133021400081231a2e024a043c001010e220404b4087810e52048e08457048e0944437835d00361e8c05c8198810f0144001807d86ee168c211406baaca0c4c92f4051a80e01f403580170cda014404b8043010d025e09180470b8204e2043c08726fa006a043c52d1a2e021436881a9238101fe405945a80a30334037805101c101f600e806b002e19b400080cd00de00de070801f006d01ae9a4856d15e2043ca76815300fa01ec93e8147030e026c035407da50e020cad4407b8b42194483340518296032402880a680d701bc023806582960142031d1bf005a0e6202ec0132a0d00c6018800e80b709440424025a246012a007c08b0a62003a000c233000202fc01240599de2011a02bc317002d013e0248df2809b0374000c001287e08cc05f82f920a242bc7dc92ed07e61a1c36086bb071a013c02c804d0462) (ReplayFast.packedGroup 5 0x16840a3800b1fa2005a005c0032692013a004d27d0005001e002801d00060034008927d0b42051c367885d10621fcc40580331a46011a002c003000a048c36885350b5619348598675091a4ca4029400580060034778814304ba1eb402340038036000c01380048007002c0038009004e000c0378123053a4ffa003c01b004e001c002c85d0fe6001477540078016000c01386e70f06001c037809f285601b2005c001002a009c005800d229e0092013c01b0016001c001800d0cde05b40818001015618a402080ea8037002c0038003001a004c013866f0206006c80080368037009c001866f000e05b4000801b0155009e006800b2ab201740254025aab2012a005c00b0052009c2d08003004a21749f4909b0d521bba012c001000e000c006866f020602ac00d954b2902125c0eb82470049002e0148001004e168400380030016040c05586d10a6a3bc41bb85ef1275009e0038003001a009c0268009016e000c005800702da01240314029800e05b400180b7001601c2013c027002b006c00a40278162003200ac01500ed006e003800300f200c404380ea802b001c001905b0155001e00a80070036011c01480e08037005400d85a1000a000c013945b28ea3baa014c01b0b4200140018671107a440ca6c87f5053a530c1c9402780de19c4750401f8da24e34a2d40158002001c00d85a1002a007c0b78122803f18a4368805b26a1005600a8001000e006c2d08003008e021429a86d106ee470449d886f0bde17c49e340158002001c00a80588037007c0068027009a004c0b88083007a022c6bb801b00be137200fc00d004e01340098003003e4284a82806e803f000c00680070026009c0269505003d009e003800d000a009c0d180850246516c368880b101a1e3c3fb8fd50ac9009e0038003001a009c36883c1008e019402b4027801a01d40eb8b5b0f5621dc37386ef0cd2166c01e8016802b484c12e805a800f00540038009001a009c01f868702c9009e0068011000e002400a83b902a6001432885a1200e01ec0ff800d0a8a15cc0ca81591c9207240e381b51ac63c9c748803901f6089c08f814f0e661ce439d871502f20b5c0394015800e003400880050172463c0c28931007e059c32885a10ae6419a003c00d0022005c01380030cd20024002800d000e048c058883d0fee3baa003c669298e3bc403740058052001c0028881002a00ac00380290012031a00ac01501a2000a015c029000e00342228027010200ac36d85e10d0a18bc31f94de805700340148015005601068a78037892e012a00ac003020619bc0028015005100ae00280070006051c04d80870205))) (q (q (ReplayFast.packedGroup 3 0x34009800900064c5c9a4951b0bbe177430684cf001e00b2005c005001a004c00487ad0005002604a8066800f0014001800d002615642a9801100690016001800d000a001c68c8011001219b400b8df724fa1eb432885a1028e21b4005811903260d8c128840f1eca1ed2005c003001a004494380232096358c052869f20c500260028007001a01bc36885ab00063464008927d0f5a051c070800b28b5001e001815715e24d242d080090ce601bc00380e0801720343fb80328013000c2d0810301d6001e368945b101a1fdc93e8033028d001600285a1003a001c7508046800f001400e80070012002c70880ea8017) (ReplayFast.packedGroup 2 0x1acc00f4007800a000c006801127ae4b4c2a9857300861152002c005000e002c004800f0026361c037400f8dce1d840068df3013e011c01094dc8013001c002800b00120054009800e802b01240824013800e0014005800d0ce60084017400f800a0034111800700161b9c3cb80050012050401d83988013)) (q (ReplayFast.packedGroup 1 0x49a48018800300140038003001a010c3d680191abe49f414781470002011c07580491b0d00060028001001201f40914009813601fc3c783930b46) (ReplayFast.packedGroup 0 0x6000468c93df0286054400b866b1de100060028003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41827 : (runProg 6 (evenMask 217) (s41827,get4 s41827 0) p41827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h31 h32 h44 h46 h48 h52 h63 h64 h84 h90 h98 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s41827 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7748 u28 28),(R u1 Z4 1)⟩,⟨Z653,Z4821,Z653,Z653⟩,⟨(R (R Z1602 u96 96) u127 127),Z5577,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7063,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z189,Z3935,(R Z7850 u44 44),Z189⟩,⟨(R u65 Z847 65),Z4973,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1864,(R (R Z5812 u107 107) u124 124),Z1864,Z1864⟩,⟨(R u63 Z2843 63),(R (R Z7255 u28 28) u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4356,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1067,(R Z5144 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z6799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,Z7437,Z3326,Z3326⟩⟩,⟨⟨Z519,Z4628,Z519,Z519⟩,⟨(R u57 Z1253 57),(R Z5305 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6887,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,(R (R Z7593 u28 28) u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R (R Z7765 u28 28) u44 44),(R u65 Z25 65)⟩,⟨(R (R Z704 u94 94) u110 110),Z4862,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5685 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7100,Z2646,Z2646⟩⟩,⟨⟨Z268,Z4055,Z268,Z268⟩,⟨Z897,Z5013,Z897,Z897⟩,⟨Z1899,Z6726,Z1899,Z1899⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7295,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4415 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1097 u30 30),(R (R Z5185 u84 84) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2068 120),Z6817,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3376,Z7468,Z3376,Z3376⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4704 u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5460,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6912,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3589,(R Z7630 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R (R (R Z7792 u31 31) u44 44) u52 52),(R u1 Z41 1)⟩,⟨(R u71 Z749 71),(R Z4909 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,Z5727,Z1735,Z1735⟩,⟨(R u120 Z2704 120),(R (R Z7150 u52 52) u98 98),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z298,(R Z4115 u124 124),Z298,Z298⟩,⟨Z940,Z5047,Z940,Z940⟩,⟨Z1927,Z6747,Z1927,Z1927⟩,⟨(R u121 Z2963 121),Z7346,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4519 u107 107),Z440,Z440⟩,⟨(R u7 Z1141 7),Z5229,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6845 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z588,Z4747,Z588,Z588⟩,⟨Z1386,(R Z5497 u124 124),Z1386,Z1386⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6956,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3635,(R (R Z7689 u28 28) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z7823 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4935 u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1816 u107 107),(R Z5766 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7182,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5107 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6775 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7400,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z488,Z4575,Z488,Z488⟩,⟨(R u32 Z1187 32),Z5269,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2207,(R Z6865 u44 44),Z2207,Z2207⟩,⟨Z3458,(R Z7557 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z625,Z4773,Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5543,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2544 121),(R Z6998 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R (R Z7728 u44 44) u52 52),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R (R Z7752 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R (R Z675 u30 30) u46 46),Z4839,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z5654 u107 107),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2613,Z7070,Z2613,Z2613⟩⟩,⟨⟨Z194,Z3974,Z194,Z194⟩,⟨(R u65 Z854 65),Z4991,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u98 98),(R Z5833 u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2855 120),(R Z7267 u98 98),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4377,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1074,(R Z5152 u84 84),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z7446 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z531,(R Z4641 u124 124),Z531,Z531⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6891 u28 28),Z2332,Z2332⟩,⟨Z3547,(R (R Z7601 u31 31) u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R (R Z7769 u31 31) u98 98),(R u65 Z29 65)⟩,⟨(R u7 Z714 7),(R Z4868 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1706 u98 98),(R Z5708 u107 107),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2655,Z7121,Z2655,Z2655⟩⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,⟨(R Z913 u84 84),(R Z5019 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1905,Z6731,Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4474,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R Z2078 u112 112),(R Z6830 u31 31),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3384,(R Z7472 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z576,(R Z4716 u124 124),Z576,Z576⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6924 u98 98),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3595,(R (R Z7644 u28 28) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R (R Z7799 u44 44) u98 98),(R u1 Z45 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4917 u84 84),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1771,Z5739,Z1771,Z1771⟩,⟨Z2723,Z7155,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z310 7),(R Z4147 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z958,(R Z5061 u84 84),Z958,Z958⟩,⟨Z1936,(R Z6756 u98 98),Z1936,Z1936⟩,⟨(R u57 Z3020 57),(R (R Z7358 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4535,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u71 Z1161 71),Z5248,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6849 u31 31),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3437,(R Z7520 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z592,(R Z4754 u84 84),Z592,Z592⟩,⟨Z1390,(R Z5523 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z6978 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7694 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R (R Z7828 u44 44) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z811,Z4956,Z811,Z811⟩,⟨Z1822,Z5779,Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z7197,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1044,(R Z5127 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6782,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z3228 63),Z7408,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4597 u107 107),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u32 Z1199 32),(R Z5275 u124 124),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2213 u44 44),(R Z6872 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3503,(R Z7563 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z632,Z4779,Z632,Z632⟩,⟨Z1485,(R Z5549 u124 124),Z1485,Z1485⟩,⟨(R u121 Z2551 121),Z7017,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,(R (R Z7735 u28 28) u31 31),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7756 u28 28),(R u1 Z16 1)⟩,⟨Z679,Z4849,Z679,Z679⟩,⟨Z1659,Z5668,Z1659,Z1659⟩,⟨Z2632,(R Z7074 u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4008,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u26 Z869 26),Z4998,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1883,(R Z5864 u124 124),Z1883,Z1883⟩,⟨(R Z2877 u127 127),Z7275,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4386 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R (R Z5160 u84 84) u107 107),Z1079,Z1079⟩,⟨Z2024,(R Z6809 u31 31),Z2024,Z2024⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z544 u107 107),Z4675,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u26 Z1296 26),(R Z5445 u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6895,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3566,(R (R Z7608 u44 44) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7777 u31 31),(R u65 Z33 65)⟩,⟨(R u71 Z733 71),Z4879,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,Z5713,Z1720,Z1720⟩,⟨Z2661,(R Z7130 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z289,(R Z4086 u107 107),Z289,Z289⟩,⟨Z917,(R Z5025 u107 107),Z917,Z917⟩,⟨Z1914,Z6737,Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7320,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4482,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5216,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),Z6834,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3390,(R (R Z7484 u44 44) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z580,Z4737,Z580,Z580⟩,⟨Z1374,(R Z5475 u107 107),Z1374,Z1374⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6928 u44 44),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3615,Z7667,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7809 u98 98),(R u65 Z66 65)⟩,⟨(R u48 (R u32 Z774 32) 48),Z4925,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨Z1788,(R Z5748 u124 124),Z1788,Z1788⟩,⟨(R Z2740 u61 61),(R Z7163 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4176 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z967 u84 84),(R Z5067 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u46 46),Z6761,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7380,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z467,(R Z4547 u124 124),Z467,Z467⟩,⟨(R u71 Z1169 71),(R Z5256 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,(R Z6853 u31 31),Z2166,Z2166⟩,⟨Z3446,(R (R Z7527 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨Z596,(R Z4760 u84 84),Z596,Z596⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5532,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6988 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R Z7707 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z161,Z3883,(R Z7832 u52 52),Z161⟩,⟨(R u1 Z821 1),Z4961,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1850,(R Z5791 u107 107),Z1850,Z1850⟩,⟨(R u62 Z2790 62),Z7212,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R Z4247 u124 124),Z334,Z334⟩,⟨Z1051,(R Z5132 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7414 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,(R Z4606 u107 107),Z500,Z500⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5281 u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6878 u44 44),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩,⟨⟨Z641,Z4807,Z641,Z641⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5555 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2567,(R Z7034 u52 52),Z2567,Z2567⟩,⟨Z3715,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R (R Z7761 u28 28) u52 52),(R u65 Z20 65)⟩,⟨(R Z700 u110 110),Z4854,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),(R Z5675 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z7079,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4031,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u26 Z878 26),Z5006,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1894,(R Z6721 u28 28),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7287 u44 44),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4403,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,(R Z5168 u84 84),Z1088,Z1088⟩,⟨(R Z2053 u56 56),Z6813,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3359,(R (R Z7457 u31 31) u44 44),Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4687 u124 124),Z548,Z548⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5455 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R Z6899 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3572,(R Z7623 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R (R Z7783 u31 31) u44 44),(R u1 Z37 1)⟩,⟨(R u71 Z742 71),(R Z4896 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5720 u107 107),Z1729,Z1729⟩,⟨Z2665,(R (R Z7135 u28 28) u52 52),Z2665,Z2665⟩⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,⟨Z926,(R Z5034 u124 124),Z926,Z926⟩,⟨Z1922,Z6743,Z1922,Z1922⟩,⟨(R u121 Z2956 121),Z7329,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4505 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,Z5224,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R (R Z6840 u28 28) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3417,Z7494,Z3417,Z3417⟩⟩,⟨⟨Z584,(R Z4742 u107 107),Z584,Z584⟩,⟨Z1378,Z5482,Z1378,Z1378⟩,⟨(R (R Z2453 u107 107) u127 127),Z6939,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3620,(R Z7682 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R (R Z7813 u44 44) u52 52) u98 98),Z88⟩,⟨Z785,Z4929,Z785,Z785⟩,⟨Z1797,(R Z5757 u107 107),Z1797,Z1797⟩,⟨(R Z2745 u61 61),Z7171,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4195,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z973,(R Z5103 u84 84),Z973,Z973⟩,⟨(R Z1950 u46 46),Z6767,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3034 57),(R (R Z7393 u44 44) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z479,Z4566,Z479,Z479⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z6859 u44 44) u98 98),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3452,(R (R Z7535 u31 31) u44 44),Z3452,Z3452⟩⟩,⟨⟨Z609,(R (R Z4766 u84 84) u124 124),Z609,Z609⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5537,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u121 Z2535 121),(R Z6994 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,(R Z7714 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z165,Z3895,(R (R Z7844 u44 44) u52 52),Z165⟩,⟨(R u1 Z828 1),Z4968,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1854,(R Z5803 u107 107),Z1854,Z1854⟩,⟨Z2837,(R (R Z7249 u28 28) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),Z4325,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1058,(R Z5138 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z6790,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,(R Z7424 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z514,(R (R Z4614 u107 107) u124 124),Z514,Z514⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5288,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2306,(R Z6883 u52 52),Z2306,Z2306⟩,⟨Z3521,(R (R Z7589 u28 28) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z649,Z4815,Z649,Z649⟩,⟨Z1590,Z5562,Z1590,Z1590⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7051 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3722,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7749 u28 28),(R u1 Z5 1)⟩,⟨Z654,Z4822,Z654,Z654⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5579 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7064 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3939 u107 107),(R (R Z7851 u44 44) u52 52),(R Z190 u84 84)⟩,⟨(R u65 Z849 65),Z4974,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u98 98),Z5824,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2848 u56 56),(R (R Z7261 u31 31) u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4363 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1070,(R (R Z5146 u84 84) u124 124),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6800,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3327,(R Z7442 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z520,Z4631,Z520,Z520⟩,⟨(R u57 Z1254 57),(R Z5308 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6888,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,(R Z7594 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R (R Z7766 u28 28) u52 52),(R u65 Z26 65)⟩,⟨Z705,Z4863,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5696 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z7104,Z2647,Z2647⟩⟩,⟨⟨Z269,Z4064,Z269,Z269⟩,⟨Z909,Z5015,Z909,Z909⟩,⟨Z1900,(R Z6727 u44 44),Z1900,Z1900⟩,⟨(R u120 Z2923 120),(R Z7297 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4416 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1098 u30 30),(R (R Z5188 u84 84) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2069,Z6823,Z2069,Z2069⟩,⟨Z3378,Z7469,Z3378,Z3378⟩⟩,⟨⟨Z573,(R Z4713 u124 124),Z573,Z573⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5462 u124 124),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6919,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3591,Z7636,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,(R (R Z7793 u31 31) u44 44),(R u1 Z42 1)⟩,⟨(R u71 Z751 71),(R Z4910 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1737,Z5728,Z1737,Z1737⟩,⟨(R (R Z2716 u84 84) u124 124),Z7152,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4135 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z942,(R Z5049 u124 124),Z942,Z942⟩,⟨Z1928,Z6749,Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7347,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 Z446 26),Z4523,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u7 Z1145 7),Z5231,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),(R (R Z6846 u28 28) u52 52),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3428,Z7515,Z3428,Z3428⟩⟩,⟨⟨Z589,(R Z4749 u124 124),Z589,Z589⟩,⟨Z1387,(R Z5501 u124 124),Z1387,Z1387⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z6961 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3641,(R Z7690 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,Z7824,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z808 u96 96) u112 112),Z4952,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1817 u107 107),Z5774,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7187,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,(R Z5109 u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6778,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7401 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4582 u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u32 Z1193 32),Z5271,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2209,Z6866,Z2209,Z2209⟩,⟨Z3498,Z7558,Z3498,Z3498⟩⟩,⟨⟨Z628,Z4774,Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5545,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7729 u44 44),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R Z7753 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z676 u30 30) u46 46),Z4841,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5657,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨Z2626,Z7071,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z4993 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u98 98),Z5853,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2858 120),(R (R Z7268 u44 44) u98 98),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4379,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1075,(R Z5153 u84 84),Z1075,Z1075⟩,⟨(R u71 Z2021 71),(R Z6804 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7447 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z540,(R Z4642 u124 124),Z540,Z540⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6892 u31 31),Z2334,Z2334⟩,⟨Z3550,(R Z7602 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R (R Z7771 u31 31) u98 98),(R u65 Z30 65)⟩,⟨(R u7 Z716 7),(R Z4870 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z5709,Z1714,Z1714⟩,⟨Z2656,(R Z7126 u52 52),Z2656,Z2656⟩⟩,⟨⟨Z286,Z4079,Z286,Z286⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5021 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1908,Z6732,Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z7302,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4477 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,Z5212,Z1105,Z1105⟩,⟨Z2083,(R Z6831 u98 98),Z2083,Z2083⟩,⟨Z3385,(R Z7479 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z577,(R Z4733 u84 84),Z577,Z577⟩,⟨Z1370,Z5469,Z1370,Z1370⟩,⟨(R u63 Z2413 63),Z6925,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,(R (R Z7648 u28 28) u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7800 u98 98),(R u65 Z62 65)⟩,⟨(R u32 Z770 32),(R (R Z4919 u84 84) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1773,(R Z5741 u124 124),Z1773,Z1773⟩,⟨Z2725,(R Z7156 u52 52),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z961,(R Z5062 u84 84),Z961,Z961⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4539,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u71 Z1163 71),(R Z5249 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6850 u31 31),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3441,(R (R Z7522 u28 28) u31 31),Z3441,Z3441⟩⟩,⟨⟨Z593,(R Z4757 u84 84),Z593,Z593⟩,⟨Z1391,Z5524,Z1391,Z1391⟩,⟨(R u57 Z2512 57),Z6979,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,(R (R Z7695 u28 28) u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7829 u44 44),Z141⟩,⟨(R u1 Z814 1),(R Z4957 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5781 u124 124),Z1825,Z1825⟩,⟨(R u62 Z2780 62),(R Z7198 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4232,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z6783 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7409 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R Z4603 u107 107),Z493,Z493⟩,⟨(R Z1205 u56 56),(R Z5277 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2283,(R Z6874 u44 44),Z2283,Z2283⟩,⟨Z3505,(R Z7564 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z635,(R Z4782 u124 124),Z635,Z635⟩,⟨Z1487,(R Z5551 u107 107),Z1487,Z1487⟩,⟨Z2556,(R Z7020 u52 52),Z2556,Z2556⟩,⟨Z3708,(R (R Z7736 u28 28) u31 31),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,(R (R Z7757 u28 28) u52 52),(R u1 Z17 1)⟩,⟨Z680,(R Z4850 u107 107),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5670 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z7075,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4010,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u26 Z873 26),(R Z5000 u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1885,Z6713,Z1885,Z1885⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7276 u52 52),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4387 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1080,(R (R Z5161 u84 84) u107 107),Z1080,Z1080⟩,⟨Z2030,(R Z6810 u98 98),Z2030,Z2030⟩,⟨Z3353,(R (R Z7451 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u107 107),Z4678,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5450,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6896,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3568,(R (R Z7610 u52 52) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R (R Z7778 u31 31) u44 44),(R u65 Z34 65)⟩,⟨(R u71 Z736 71),(R Z4881 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R Z5715 u124 124),Z1723,Z1723⟩,⟨Z2662,(R Z7132 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z290,Z4091,Z290,Z290⟩,⟨Z919,(R (R Z5027 u107 107) u124 124),Z919,Z919⟩,⟨Z1919,(R Z6738 u28 28),Z1919,Z1919⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5217,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z6835 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3412,(R Z7485 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z581,Z4739,Z581,Z581⟩,⟨Z1375,(R Z5476 u107 107),Z1375,Z1375⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6931,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3616,Z7668,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R (R Z7810 u52 52) u98 98),(R u65 Z67 65)⟩,⟨(R u48 Z776 48),Z4926,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1790,(R Z5753 u107 107),Z1790,Z1790⟩,⟨(R Z2741 u61 61),Z7166,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4182 u84 84) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z968 u84 84),(R Z5069 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1946 u46 46),(R Z6762 u52 52),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7382,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z470,(R Z4548 u124 124),Z470,Z470⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z6854 u31 31) u52 52),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3447,(R Z7528 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z597,(R Z4762 u84 84),Z597,Z597⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5533 u107 107),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2522 57),(R Z6990 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,(R (R Z7708 u44 44) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z162,Z3884,(R Z7837 u44 44),Z162⟩,⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,(R Z5792 u107 107),Z1851,Z1851⟩,⟨(R u62 Z2792 62),(R Z7217 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4248 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1053,(R Z5133 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z6787,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7415 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4607 u107 107),Z503,Z503⟩,⟨Z1235,(R (R Z5283 u107 107) u124 124),Z1235,Z1235⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z6879 u44 44) u52 52),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3515,(R Z7584 u44 44),Z3515,Z3515⟩⟩,⟨⟨Z644,Z4809,Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5557 u107 107) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2579,(R Z7043 u28 28),Z2579,Z2579⟩,⟨Z3716,(R (R Z7741 u28 28) u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7762 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4857 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R Z5676 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z7080 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z247,(R Z4042 u124 124),Z247,Z247⟩,⟨(R u26 Z879 26),Z5007,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1895,(R Z6723 u98 98),Z1895,Z1895⟩,⟨(R u128 (R u120 Z2913 120) 128),(R (R Z7288 u44 44) u52 52),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z386,Z4407,Z386,Z386⟩,⟨Z1089,(R (R Z5170 u84 84) u124 124),Z1089,Z1089⟩,⟨Z2057,(R Z6814 u44 44),Z2057,Z2057⟩,⟨Z3372,(R Z7458 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z551,Z4695,Z551,Z551⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,⟨Z3574,(R Z7625 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R (R Z7787 u31 31) u44 44),(R u1 Z38 1)⟩,⟨(R u71 Z745 71),(R Z4899 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1731,(R Z5721 u107 107),Z1731,Z1731⟩,⟨(R u120 Z2693 120),(R Z7145 u98 98),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z294,Z4106,Z294,Z294⟩,⟨Z928,Z5042,Z928,Z928⟩,⟨Z1923,(R Z6744 u44 44),Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z7332,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z5225,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6841 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,(R Z7497 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z585,Z4743,Z585,Z585⟩,⟨Z1379,Z5484,Z1379,Z1379⟩,⟨(R u48 Z2463 48),Z6941,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3627,(R (R Z7683 u44 44) u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R (R Z7814 u44 44) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,Z4931,Z795,Z795⟩,⟨(R Z1813 u107 107),(R (R Z5759 u107 107) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2757,Z7175,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),Z4199,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R Z5104 u84 84),Z976,Z976⟩,⟨Z1954,Z6772,Z1954,Z1954⟩,⟨(R u121 Z3059 121),(R Z7394 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z481,Z4567,Z481,Z481⟩,⟨Z1177,Z5264,Z1177,Z1177⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6860 u98 98),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3454,Z7547,Z3454,Z3454⟩⟩,⟨⟨Z620,Z4769,Z620,Z620⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5538,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2538 121),(R Z6995 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,(R Z7716 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z166,Z3899,(R Z7845 u44 44),Z166⟩,⟨(R u65 Z840 65),Z4969,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1861,(R (R Z5805 u107 107) u124 124),Z1861,Z1861⟩,⟨Z2838,(R Z7250 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),Z4327,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1060,(R (R Z5139 u84 84) u107 107),Z1060,Z1060⟩,⟨(R u7 Z1997 7),(R Z6791 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7427,Z3321,Z3321⟩⟩,⟨⟨Z515,(R (R Z4615 u107 107) u124 124),Z515,Z515⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5290 u124 124),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z650,Z4816,Z650,Z650⟩,⟨Z1591,(R Z5564 u124 124),Z1591,Z1591⟩,⟨(R Z2585 u58 58),(R Z7058 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3733,(R (R Z7745 u28 28) u98 98),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R (R Z7750 u28 28) u44 44),(R u1 Z6 1)⟩,⟨Z657,(R Z4824 u124 124),Z657,Z657⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5582 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7068,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R Z191 u84 84),Z3955,(R Z7852 u52 52),(R Z191 u84 84)⟩,⟨(R u65 Z851 65),Z4975,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u98 98),(R Z5826 u124 124),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2852 120),(R Z7265 u98 98),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4364 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,(R (R Z5148 u84 84) u107 107),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6801,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R (R Z7444 u28 28) u31 31),Z3328,Z3328⟩⟩,⟨⟨Z522,Z4635,Z522,Z522⟩,⟨(R u121 Z1274 121),Z5420,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6889,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R (R Z7595 u28 28) u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R Z7767 u28 28),(R u65 Z27 65)⟩,⟨(R u7 Z707 7),Z4864,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5700 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7105 u52 52),Z2649,Z2649⟩⟩,⟨⟨Z270,Z4067,Z270,Z270⟩,⟨(R (R Z911 u84 84) u90 90),Z5016,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R Z6729 u52 52),Z1902,Z1902⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7299 u98 98),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4470,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1101 u30 30),Z5208,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2072 120),Z6824,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3380,(R Z7470 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z574,(R Z4714 u124 124),Z574,Z574⟩,⟨(R Z1365 u28 28),(R Z5464 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2408 48),Z6920,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3593,(R Z7639 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R (R Z7794 u31 31) u52 52),(R u1 Z43 1)⟩,⟨Z754,(R Z4911 u84 84),Z754,Z754⟩,⟨Z1765,(R Z5730 u124 124),Z1765,Z1765⟩,⟨Z2719,Z7153,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z943,(R Z5052 u124 124),Z943,Z943⟩,⟨Z1930,Z6751,Z1930,Z1930⟩,⟨Z3018,Z7352,Z3018,Z3018⟩⟩,⟨⟨(R u26 Z450 26),Z4531,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u7 Z1148 7),(R Z5233 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z6847 u28 28),Z2136,Z2136⟩,⟨Z3430,Z7517,Z3430,Z3430⟩⟩,⟨⟨Z590,(R Z4751 u84 84),Z590,Z590⟩,⟨Z1388,(R Z5504 u124 124),Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6969 u52 52),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3642,(R Z7692 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7825 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z809 u96 96) u112 112),Z4954,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4221,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1030,(R Z5111 u84 84),Z1030,Z1030⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6779,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7402 u31 31),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4583 u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1194,Z5272,Z1194,Z1194⟩,⟨(R Z2210 u44 44),(R Z6867 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3500,(R Z7559 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z629,Z4776,Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),Z5546,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7002 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R (R (R Z7733 u28 28) u31 31) u98 98),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R Z7754 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z677 u30 30) u46 46),Z4845,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5659,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2629,(R Z7072 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4002,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,Z4994,Z859,Z859⟩,⟨Z1871,(R Z5855 u124 124),Z1871,Z1871⟩,⟨Z2863,(R (R Z7270 u52 52) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z364 71),Z4380,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R (R Z5155 u84 84) u124 124),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6807,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7448 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z541 u107 107),(R Z4643 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1280 121),Z5427,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z6893 u98 98),Z2336,Z2336⟩,⟨Z3563,(R Z7605 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R (R (R Z7772 u31 31) u44 44) u98 98),(R u65 Z31 65)⟩,⟨(R u7 Z720 7),(R (R Z4874 u107 107) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1717,Z5711,Z1717,Z1717⟩,⟨Z2659,(R (R Z7128 u28 28) u31 31),Z2659,Z2659⟩⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,⟨(R Z915 u90 90),(R Z5023 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1909,Z6733,Z1909,Z1909⟩,⟨(R u57 Z2941 57),(R Z7303 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4478 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,(R Z5213 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R Z7481 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z578,Z4734,Z578,Z578⟩,⟨Z1372,(R Z5471 u124 124),Z1372,Z1372⟩,⟨(R u63 Z2420 63),Z6926,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3613,(R (R Z7650 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R (R Z7801 u52 52) u98 98),(R u65 Z63 65)⟩,⟨(R u48 Z771 48),Z4922,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1782,Z5743,Z1782,Z1782⟩,⟨Z2731,Z7157,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4154 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z964 u84 84),(R Z5063 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1940,Z6759,Z1940,Z1940⟩,⟨(R u57 Z3022 57),(R Z7370 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4540,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6851 u31 31),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z594,(R Z4758 u84 84),Z594,Z594⟩,⟨Z1392,Z5528,Z1392,Z1392⟩,⟨(R u57 Z2515 57),(R Z6980 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,(R Z7698 u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z157,Z3881,(R Z7830 u52 52),Z157⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,(R Z5784 u124 124),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z7199,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1049,(R (R Z5129 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z6784 u31 31),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7412,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,(R Z4604 u107 107),Z496,Z496⟩,⟨(R u120 Z1212 120),(R Z5279 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6875,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z637,Z4801,Z637,Z637⟩,⟨Z1490,(R Z5553 u107 107),Z1490,Z1490⟩,⟨Z2560,(R Z7031 u44 44),Z2560,Z2560⟩,⟨Z3710,(R (R (R Z7737 u28 28) u31 31) u44 44),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7759 u28 28) u44 44),(R u1 Z18 1)⟩,⟨Z683,Z4851,Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5672 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7077,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4014 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u26 Z875 26),Z5002,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1888,Z6715,Z1888,Z1888⟩,⟨(R u120 Z2910 120),Z7278,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4391,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1082,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1082,Z1082⟩,⟨(R u48 Z2041 48),Z6811,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3355,(R Z7452 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z546,Z4679,Z546,Z546⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5452 u124 124),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6897 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3569,Z7613,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7779 u31 31),Z35⟩,⟨(R u71 Z739 71),Z4890,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5717 u107 107),Z1724,Z1724⟩,⟨Z2663,(R (R Z7133 u28 28) u44 44),Z2663,Z2663⟩⟩,⟨⟨Z291,Z4098,Z291,Z291⟩,⟨Z921,Z5030,Z921,Z921⟩,⟨Z1920,(R Z6740 u98 98),Z1920,Z1920⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7324 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4495,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5218,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z6837 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z7487,Z3413,Z3413⟩⟩,⟨⟨Z582,Z4740,Z582,Z582⟩,⟨Z1376,(R Z5477 u107 107),Z1376,Z1376⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6936 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3618,(R Z7671 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7811 u98 98),(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4927,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1791,(R Z5755 u107 107),Z1791,Z1791⟩,⟨(R Z2743 u61 61),(R Z7167 u44 44),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4183 u84 84) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z969,(R (R Z5071 u84 84) u124 124),Z969,Z969⟩,⟨(R Z1948 u46 46),Z6764,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3032 57),Z7391,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z473,Z473⟩,⟨(R u71 Z1172 71),(R Z5259 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6857 u98 98),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3449,(R (R Z7529 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z598,(R Z4763 u84 84),Z598,Z598⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5534,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2524 57),(R (R Z6992 u28 28) u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,(R (R Z7710 u52 52) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z163,Z3885,(R (R Z7838 u44 44) u52 52),Z163⟩,⟨(R u1 Z825 1),(R Z4964 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1852,(R (R Z5794 u107 107) u124 124),Z1852,Z1852⟩,⟨Z2825,Z7224,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4315,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,(R Z5134 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6788,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩,⟨⟨Z506,(R Z4608 u107 107),Z506,Z506⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5286,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6880 u44 44),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3517,(R Z7586 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z646,(R Z4811 u124 124),Z646,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),Z5560,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7046,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3718,(R (R Z7742 u28 28) u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R Z7763 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4859 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1680,(R (R Z5678 u107 107) u124 124),Z1680,Z1680⟩,⟨Z2643,Z7081,Z2643,Z2643⟩⟩,⟨⟨Z263,(R Z4043 u124 124),Z263,Z263⟩,⟨(R u26 Z882 26),Z5008,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1897,Z6724,Z1897,Z1897⟩,⟨(R u120 Z2914 120),(R Z7289 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z387,Z4408,Z387,Z387⟩,⟨Z1092,(R Z5179 u84 84),Z1092,Z1092⟩,⟨(R u120 Z2059 120),Z6815,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3373,(R Z7461 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4702 u124 124),Z557,Z557⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨(R u48 Z2402 48),(R Z6909 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3575,(R Z7627 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R (R Z7789 u31 31) u52 52),(R u1 Z39 1)⟩,⟨(R u71 Z746 71),(R Z4904 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1732,(R (R Z5723 u107 107) u124 124),Z1732,Z1732⟩,⟨Z2695,(R Z7146 u98 98),Z2695,Z2695⟩⟩,⟨⟨Z295,Z4107,Z295,Z295⟩,⟨Z932,Z5043,Z932,Z932⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z7333 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4508 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z5226 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6843 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z7499 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z586,Z4745,Z586,Z586⟩,⟨Z1381,(R Z5486 u124 124),Z1381,Z1381⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6942 u44 44),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3632,(R Z7685 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R Z7821 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z805 u96 96),Z4932,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨Z2761,Z7176,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z982,(R Z5105 u84 84),Z982,Z982⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z6773,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7396,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z484,Z4571,Z484,Z484⟩,⟨Z1182,(R Z5266 u124 124),Z1182,Z1182⟩,⟨Z2202,(R (R Z6861 u52 52) u98 98),Z2202,Z2202⟩,⟨Z3455,(R Z7548 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z621,Z4770,Z621,Z621⟩,⟨Z1447,(R Z5540 u124 124),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z6996 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7723 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z182,(R Z3903 u84 84),(R Z7846 u52 52),Z182⟩,⟨(R u65 Z843 65),(R Z4970 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,(R Z5807 u107 107),Z1862,Z1862⟩,⟨(R u63 Z2840 63),(R (R Z7253 u28 28) u44 44),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1062,(R Z5140 u84 84),Z1062,Z1062⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,(R Z7434 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z517,(R (R Z4616 u107 107) u124 124),Z517,Z517⟩,⟨(R u57 Z1248 57),Z5299,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z6885,Z2313,Z2313⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z651,(R Z4817 u107 107),Z651,Z651⟩,⟨(R Z1600 u96 96),Z5573,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7060 u98 98),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3735,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7751 u28 28),(R u1 Z7 1)⟩,⟨Z663,Z4838,Z663,Z663⟩,⟨(R Z1605 u127 127),Z5653,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7069,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3967 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u65 Z853 65),(R Z4977 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u98 98),(R Z5830 u124 124),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2854 120),(R Z7266 u98 98),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4374,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1073,(R Z5151 u84 84),Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R Z6802 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R (R Z7445 u28 28) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z525,Z4636,Z525,Z525⟩,⟨(R u121 Z1276 121),Z5421,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),Z6890,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R (R Z7768 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u7 Z710 7),(R Z4866 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5703 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7106,Z2652,Z2652⟩⟩,⟨⟨Z272,Z4074,Z272,Z272⟩,⟨(R (R Z912 u84 84) u90 90),Z5017,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1903,Z6730,Z1903,Z1903⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7300,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4472,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1102 u30 30),Z5210,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2075 120),(R Z6829 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩,⟨⟨Z575,(R Z4715 u124 124),Z575,Z575⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6922 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3594,(R (R Z7643 u28 28) u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R Z7795 u31 31),(R u1 Z44 1)⟩,⟨Z758,(R (R Z4912 u84 84) u107 107),Z758,Z758⟩,⟨Z1770,Z5738,Z1770,Z1770⟩,⟨Z2722,(R Z7154 u44 44),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z308 7),(R Z4144 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z954,(R Z5059 u84 84),Z954,Z954⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7353 u28 28) u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u26 Z452 26),Z4532,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u71 Z1158 71),Z5247,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R (R Z6848 u31 31) u98 98),Z2145,Z2145⟩,⟨Z3434,(R Z7518 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z591,(R Z4753 u84 84),Z591,Z591⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨Z2507,Z6975,Z2507,Z2507⟩,⟨Z3644,(R (R Z7693 u28 28) u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7827 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z810 u96 96) u112 112),Z4955,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1819,(R Z5777 u124 124),Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),Z7195,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4223,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,(R (R Z5113 u84 84) u124 124),Z1032,Z1032⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z7404,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4590 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u32 Z1196 32),Z5273,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2212 u44 44),Z6869,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3501,(R (R Z7562 u44 44) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z631,Z4778,Z631,Z631⟩,⟨Z1484,Z5547,Z1484,Z1484⟩,⟨(R u121 Z2550 121),(R (R Z7005 u31 31) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,(R (R Z7734 u28 28) u31 31),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7755 u28 28) u44 44),(R u1 Z15 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z4847 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z5661 u124 124),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2630,(R Z7073 u31 31),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4004,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,Z4997,Z864,Z864⟩,⟨Z1879,(R Z5858 u124 124),Z1879,Z1879⟩,⟨Z2864,Z7273,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z365 71),Z4383,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R (R Z5159 u84 84) u107 107),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6808 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R (R Z7449 u28 28) u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z543 u107 107),(R Z4644 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1282 u90 90),(R Z5429 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,⟨Z3564,(R Z7607 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7776 u31 31),(R u65 Z32 65)⟩,⟨(R u7 Z723 7),Z4877,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z5712,Z1718,Z1718⟩,⟨Z2660,(R (R Z7129 u28 28) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5024 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1911,Z6735,Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R Z7312 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4480 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7483 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z579,Z4736,Z579,Z579⟩,⟨Z1373,(R Z5473 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6927,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3614,(R (R Z7656 u31 31) u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R (R Z7808 u44 44) u98 98),(R u65 Z64 65)⟩,⟨(R u32 Z772 32),Z4923,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1787,(R Z5745 u124 124),Z1787,Z1787⟩,⟨Z2735,Z7158,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),(R Z4159 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,(R Z6760 u44 44),Z1943,Z1943⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7378,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z462,(R Z4545 u124 124),Z462,Z462⟩,⟨(R u71 Z1167 71),Z5254,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6852 u31 31) u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z595,(R (R Z4759 u84 84) u107 107),Z595,Z595⟩,⟨Z1393,(R Z5530 u124 124),Z1393,Z1393⟩,⟨(R u57 Z2516 57),Z6985,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,(R (R Z7701 u31 31) u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,Z3882,Z7831,Z160⟩,⟨(R u1 Z819 1),Z4960,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1849,(R Z5790 u107 107),Z1849,Z1849⟩,⟨(R u62 Z2789 62),(R Z7200 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4240,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1050,(R Z5130 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1987 7),(R Z6785 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7413 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R Z4605 u107 107),Z499,Z499⟩,⟨(R u120 Z1224 120),(R Z5280 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6876 u52 52),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3508,(R Z7578 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z638,Z4802,Z638,Z638⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5554 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2566,(R (R Z7032 u44 44) u52 52),Z2566,Z2566⟩,⟨Z3713,(R (R Z7738 u28 28) u31 31),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7760 u28 28),(R u65 Z19 65)⟩,⟨Z689,Z4853,Z689,Z689⟩,⟨(R u1 Z1668 1),(R Z5674 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2635 u52 52),(R Z7078 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4030,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z877,(R Z5003 u107 107),Z877,Z877⟩,⟨Z1893,Z6716,Z1893,Z1893⟩,⟨(R u120 Z2911 120),(R Z7283 u44 44),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4399,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1083,(R Z5166 u84 84),Z1083,Z1083⟩,⟨(R u48 Z2048 48),Z6812,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3357,(R Z7454 u31 31),Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z4686 u124 124),Z547,Z547⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5454,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6898,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,(R Z7616 u52 52),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R (R Z7780 u31 31) u52 52),(R u1 Z36 1)⟩,⟨(R u71 Z740 71),(R Z4892 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5719 u107 107),Z1726,Z1726⟩,⟨Z2664,(R Z7134 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,⟨Z924,Z5032,Z924,Z924⟩,⟨Z1921,Z6741,Z1921,Z1921⟩,⟨(R u121 Z2955 121),Z7327,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5220 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,(R Z7491 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z583,Z4741,Z583,Z583⟩,⟨Z1377,(R (R Z5479 u107 107) u124 124),Z1377,Z1377⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6938 u98 98),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3619,(R Z7674 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3864,(R (R Z7812 u44 44) u98 98),(R Z87 u98 98)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4928 u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1794,(R Z5756 u107 107),Z1794,Z1794⟩,⟨(R Z2744 u61 61),(R Z7170 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4184 u84 84) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z971,(R (R Z5100 u84 84) u124 124),Z971,Z971⟩,⟨(R Z1949 u46 46),Z6766,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3033 57),(R Z7392 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z477,Z4559,Z477,Z477⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6858 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3451,(R Z7530 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4764 u84 84),Z599,Z599⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5536,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2530,(R (R Z6993 u28 28) u98 98),Z2530,Z2530⟩,⟨Z3670,Z7713,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R Z7843 u44 44),Z164⟩,⟨(R u1 Z827 1),Z4967,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1853,(R Z5802 u107 107),Z1853,Z1853⟩,⟨(R u63 Z2836 63),(R (R Z7248 u28 28) u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,(R (R Z5136 u84 84) u124 124),Z1056,Z1056⟩,⟨(R u7 Z1995 7),(R Z6789 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7421 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z512,(R (R Z4613 u107 107) u124 124),Z512,Z512⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5287,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2295,(R Z6881 u52 52),Z2295,Z2295⟩,⟨Z3519,(R (R Z7588 u28 28) u31 31),Z3519,Z3519⟩⟩,⟨⟨Z647,Z4814,Z647,Z647⟩,⟨(R Z1499 u125 125),Z5561,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7049 u44 44),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3719,(R (R Z7743 u28 28) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R (R (R Z7764 u28 28) u44 44) u52 52),(R u65 Z23 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z4860,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5683,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7097 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z267,(R Z4044 u124 124),Z267,Z267⟩,⟨(R u26 Z884 26),(R Z5010 u124 124),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1898,Z6725,Z1898,Z1898⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7294,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4414 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1095,(R (R Z5181 u84 84) u124 124),Z1095,Z1095⟩,⟨(R u120 Z2062 120),(R Z6816 u52 52),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3375,(R Z7463 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4703 u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1361,Z5459,Z1361,Z1361⟩,⟨(R u48 Z2403 48),Z6911,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3579,(R (R Z7628 u44 44) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R (R Z7791 u31 31) u44 44),(R u1 Z40 1)⟩,⟨(R u71 Z748 71),(R Z4907 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5726,Z1734,Z1734⟩,⟨(R u120 Z2698 120),(R Z7147 u98 98),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z296,(R Z4114 u124 124),Z296,Z296⟩,⟨Z938,(R Z5045 u124 124),Z938,Z938⟩,⟨Z1925,(R Z6746 u52 52),Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4515,Z436,Z436⟩,⟨(R u7 Z1139 7),Z5227,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7508 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z587,Z4746,Z587,Z587⟩,⟨Z1385,Z5495,Z1385,Z1385⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6955 u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3633,(R (R Z7688 u28 28) u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,Z7822,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z806 u112 112),Z4933,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1815 u107 107),Z5764,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2764,Z7181,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5106 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6774,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7398,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4574,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u32 Z1184 32),(R Z5268 u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2204,Z6864,Z2204,Z2204⟩,⟨Z3456,(R Z7553 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z624,Z4772,Z624,Z624⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5542 u107 107),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7727 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3931,(R (R Z7849 u44 44) u52 52),(R Z188 u84 84)⟩,⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R (R Z5809 u107 107) u124 124),Z1863,Z1863⟩,⟨(R u63 Z2842 63),(R Z7254 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4347,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1064,(R Z5142 u84 84),Z1064,Z1064⟩,⟨(R u71 Z2010 71),(R Z6796 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,(R Z7436 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z518,Z4627,Z518,Z518⟩,⟨(R u57 Z1250 57),(R Z5301 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6886,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z652,Z4820,Z652,Z652⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5575 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2590,Z7061,Z2590,Z2590⟩,⟨Z3737,(R (R Z7747 u28 28) u98 98),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41827 ok41827)
