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
private def s38929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 936849888569327652) (lf 57349)) (node (lf 1335331) (lf 112159246352436) (lf 1335331) (lf 1335331)) (node (lf 954875284611965060) (lf 8265096202707324796972) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 999919527894007962) (lf 7674512142180183867400) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 4899151881) (lf 3178821) (lf 972885284000301124) (lf 4899151881)) (node (lf 1417261) (lf 954873081494143048) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 8486457137089800208438) (lf 50033081294923) (lf 50033081294923)) (node (lf 108203214782563847118798886) (lf 7453367386077380771848) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 3424615) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 1117019160754192486) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 1117012562409193562) (lf 16040730831) (lf 16040730831)) (node (lf 893005) (lf 7969903243938975268876) (lf 893005) (lf 893005))) (node (node (lf 50031738707987) (lf 123151744958475) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 774704901304713244) (lf 4228341807) (lf 4228341807)) (node (lf 14967054535) (lf 1103490771497566246) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 828752501456273430) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204357) (lf 3195163) (lf 7305703377987562766374) (lf 1204357)) (node (lf 6778363941) (lf 136348502523956) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 100062269456436) (lf 48933166964805) (lf 48933166964805)) (node (lf 12913153249393756454942) (lf 6051225685288554807304) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1663115) (lf 3260747) (lf 7969903274725300846660) (lf 1663115)) (node (lf 95119232770189) (lf 1008918476045942860) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 8560262102494514708488) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 954857684640038936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223377) (lf 1103490769484300296) (lf 6510223377) (lf 6510223377)) (node (lf 7449976913) (lf 7231862348601457147924) (lf 7449976913) (lf 7449976913))) (node (node (lf 8043618172539877081226) (lf 837755301658050588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564849) (lf 8486322014807327686684) (lf 1564849) (lf 1564849)) (node (lf 1108004269683425430) (lf 1103509463866605616) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105581) (lf 7969849206241004863510) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2483101701) (lf 3522857) (lf 7674755353052736733222) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1008906381418037302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 954875276826345524) (lf 48933703852041) (lf 48933703852041)) (node (lf 123710025179345) (lf 6494001586253917896712) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6346382602072256233604) (lf 3490133) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 116557561495636) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 981894676641169480) (lf 121509793849541) (lf 121509793849541)) (node (lf 860261) (lf 7969660049559096819724) (lf 860261) (lf 860261))) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 981884780365135896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586627) (lf 1103472078591655956) (lf 6107586627) (lf 6107586627)) (node (lf 13651122103079349665842) (lf 7453277320681902964756) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10537312397) (lf 1035913683047514123) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 8265123215508996046876) (lf 13356277955) (lf 13356277955)) (node (lf 12691900407449987383320) (lf 1103496271203270726) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105569) (lf 7453277323980437848090) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 855785096081817648) (lf 13221666949)) (node (lf 1333122667527831560) (lf 981886982408585274) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107132035269) (lf 1035951066443415604) (lf 128107132035269) (lf 128107132035269)) (node (lf 15504007331) (lf 7969786148149640167432) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 3342687) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 123154362826848) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 8486511192379956658252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960203) (lf 828753600296828940) (lf 16040960203) (lf 16040960203))) (node (node (lf 10256632915856673923078) (lf 100064886702104) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911276699) (lf 112156897542168) (lf 105015911276699) (lf 105015911276699)) (node (lf 12544308436063486509076) (lf 1103473179177041956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958517) (lf 7969876226739257507860) (lf 958517) (lf 958517))) (node (node (lf 1564831) (lf 1008900880973791243) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 7822239236948668891180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1558297154224275530) (lf 7231754255613330292744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 7231889378995314442276) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 7453340379872779288612) (lf 548869)) (node (lf 11208532131) (lf 116557561364532) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 8265123224305089069100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 14832853149) (lf 8781316786604770230280) (lf 14832853149) (lf 14832853149))) (node (node (lf 900799099506311300) (lf 3342661) (lf 1044943977549987910) (lf 900799099506311300)) (node (lf 59926403964965) (lf 109957874253835) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175256455500821782538) (lf 8486484158687564480566) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608643271) (lf 8560172030501967134728) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 3408241) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 837755296490422296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 6124994653782087483412) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008792731) (lf 9328951320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 819740897712701468) (lf 12819325087) (lf 12819325087)) (node (lf 14564253847) (lf 1103503965637296166) (lf 14564253847) (lf 14564253847)) (node (lf 1693419988130267224) (lf 7010510428015306260502) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1335431) (lf 3326235) (lf 855785095410728998) (lf 1335431)) (node (lf 11544076450) (lf 900819990092513334) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874311) (lf 954865381221548084) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967070927) (lf 7305604282303086018568) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217805837) (lf 3440973) (lf 8560262135479863541828) (lf 42334217805837)) (node (lf 130304007577741) (lf 1035940073541779532) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 981886980059775034) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1116987273641295896) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 1103503963624030216) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449747505) (lf 8560027921910960783380) (lf 7449747505) (lf 7449747505))) (node (node (lf 156132597514260) (lf 900805696709787676) (lf 156132597514260) (lf 156132597514260)) (node (lf 1548473) (lf 7822320292945868685340) (lf 1548473) (lf 1548473)) (node (lf 53332287332425) (lf 134703463465030) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007261) (lf 7674755344256643710998) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 8560226090190170095654) (lf 4630618117)) (node (lf 3288653861) (lf 1035927978913873974) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485861384) (lf 1035940071326974004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17248821471) (lf 7453232278088559411208) (lf 17248821471) (lf 17248821471))) (node (node (lf 7527046286980775231620) (lf 3277145) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1117009263874179083) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1035937872303915080) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032777) (lf 6051207673089068548108) (lf 8121032777) (lf 8121032777))) (node (node (lf 85771907383428) (lf 100064618266635) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1116992771199516696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 855785094202769428) (lf 2007219) (lf 2007219))) (node (node (lf 14832345229) (lf 94567060111404) (lf 14832345229) (lf 14832345229)) (node (lf 13624729795) (lf 9150593952646429409308) (lf 13624729795) (lf 13624729795)) (node (lf 16711885013) (lf 1103500669920936016) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3522871) (lf 1044936280431722544) (lf 73735)) (node (lf 90067113590792198824411146) (lf 102261292744715) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 1117019159478976564) (lf 128106595131529) (lf 128106595131529)) (node (lf 107598678076773038304280644) (lf 891813890416492552) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302663) (lf 3473761) (lf 1302663) (lf 1302663)) (node (lf 3288719405) (lf 1035951066443415563) (lf 3288719405) (lf 3288719405)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (node (lf 15906463915) (lf 7969759128750899150860) (lf 15906463915) (lf 15906463915))) (node (node (lf 12282224791) (lf 109960223064088) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221082) (lf 1008922871206674456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510599237829) (lf 1103489671851704356) (lf 121510599237829) (lf 121510599237829)) (node (lf 991351) (lf 7969885233938512265236) (lf 991351) (lf 991351))) (node (node (lf 14966579355) (lf 1035922479140667403) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 837764095402262572) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610379350219) (lf 7969624018563054534664) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 7969930278730879074340) (lf 286731)) (node (lf 11476983971) (lf 123154362794036) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 9150593961442522431532) (lf 13893181639) (lf 13893181639)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045))) (node (node (lf 1138699) (lf 3260743) (lf 972891881070067792) (lf 1138699)) (node (lf 11068532859376786292772) (lf 1035937874786959432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410282221763) (lf 1116992771199893558) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777063) (lf 8560181037701221892104) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940553) (lf 3506545) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461588500) (lf 1008892084880637976) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5436465229) (lf 1103466580228128776) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 7010438369321756573716) (lf 1957999) (lf 1957999))) (node (node (lf 120409073885339) (lf 774704906874748956) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309471) (lf 981870486713958428) (lf 105015911309471) (lf 105015911309471)) (node (lf 14161600663) (lf 134702523826218) (lf 14161600663) (lf 14161600663)) (node (lf 141303956185305) (lf 7453277321781414592534) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597579) (lf 3490077) (lf 936849888703545382) (lf 1597579)) (node (lf 11544076420) (lf 954863185621057590) (lf 11544076420) (lf 11544076420)) (node (lf 57729259986953) (lf 1116994970222805044) (lf 57729259986953) (lf 57729259986953)) (node (lf 53332690018385) (lf 6493992579054663139336) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95117487743109) (lf 3178833) (lf 8191327255104513048646) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 1117004867103031372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12248998395249496195084) (lf 1116994970223149114) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 112155286732824) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229322191048) (lf 1103463281961631756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657385143260282928) (lf 7231871355800711905300) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10537361557) (lf 954848892238331932) (lf 10537361557) (lf 10537361557)) (node (lf 2105529) (lf 7822338307344378200092) (lf 2105529) (lf 2105529)) (node (lf 48933972287513) (lf 134705745166440) (lf 48933972287513) (lf 48933972287513)) (node (lf 1810621) (lf 6272631660065350516762) (lf 1810621) (lf 1810621)))) (node (node (node (lf 9463472261) (lf 3440941) (lf 7231916403891613597738) (lf 9463472261)) (node (lf 7046832167) (lf 1116992772475125814) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 116554944118836) (lf 110514274869385) (lf 110514274869385)) (node (lf 15101272273) (lf 8781397851398063046664) (lf 15101272273) (lf 15101272273))) (node (node (lf 647185) (lf 3440987) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 119853479051275) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301325) (lf 8265096220299510841420) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915977) (lf 7674521151578461880332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954848892909928580) (lf 136348770959367) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 918844280247222296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728659) (lf 1103512760522489876) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 837764092583575563) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 918828887084269612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 7010510435711887654948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3473723) (lf 7969930285327948841008) (lf 1122439)) (node (lf 102816082665643) (lf 1035930178205564986) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906121) (lf 900819987743703094) (lf 128107668906121) (lf 128107668906121)) (node (lf 107598678076773038304034852) (lf 999900281473581064) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1695903) (lf 3375461) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 126452897726564) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 8486511196778003169364) (lf 6375989323) (lf 6375989323)) (node (lf 15235375275) (lf 8560081960708442816524) (lf 15235375275) (lf 15235375275))) (node (node (lf 48929945346057) (lf 112159514787864) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548475) (lf 119853479051288) (lf 1548475) (lf 1548475)) (node (lf 9003002018649834406084) (lf 1103509463061299236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974903) (lf 7969930269934786052116) (lf 974903) (lf 974903))) (node (node (lf 1302685) (lf 100064618266676) (lf 1302685) (lf 1302685)) (node (lf 112713432342661) (lf 900814490185564204) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610245066955) (lf 6051198663690790535176) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7453277329477995986980) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548899) (lf 3424537) (lf 8781695104366632828964) (lf 548899)) (node (lf 15235113123) (lf 6711312395) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 900819985864507444) (lf 15503843527) (lf 15503843527)) (node (lf 1826911) (lf 7453160220494521352200) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 3457353) (lf 7674737355146901635140) (lf 614411)) (node (lf 11068532859376786243596) (lf 954875276826345483) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 8265060181606887161914) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 7969930263337716285448) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 94561490010136) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448841) (lf 1103478674856214536) (lf 5436448841) (lf 5436448841)) (node (lf 16040911055) (lf 6125057704176870785044) (lf 16040911055) (lf 16040911055))) (node (node (lf 6862900449933387776138) (lf 85765396856843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564861) (lf 1116978477548339228) (lf 1564861) (lf 1564861)) (node (lf 16577519767) (lf 1103490772168654896) (lf 16577519767) (lf 16577519767)) (node (lf 9445854497302812229816) (lf 909828289865531414) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 981884780365135883) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 1008916274136809524) (lf 57730333745221) (lf 57730333745221)) (node (lf 1585320401457315920) (lf 7453223270889304653832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 3375445) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1008922873824018516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 9150503904843137646664) (lf 114912724082885) (lf 114912724082885)) (node (lf 860263) (lf 7231790286609372577804) (lf 860263) (lf 860263))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 6711312408) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322158224) (lf 1103478675124649996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974899) (lf 7969741118750436147220) (lf 974899) (lf 974899))) (node (node (lf 86322065875085) (lf 1008892087766876188) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 8265096193911231774748) (lf 5033730115) (lf 5033730115)) (node (lf 66526963769369) (lf 1103496271069052996) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640652350) (lf 8560027925209495666714) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 909828291207708714) (lf 10000375941)) (node (lf 7046733833) (lf 918836587893719098) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906183) (lf 119853479051316) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859683) (lf 828759097586614280) (lf 1859683) (lf 1859683))) (node (node (lf 1187979) (lf 3162463) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1117012562409111559) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 8265123241897275113548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355080093896) (lf 7453178237092054122508) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 30238650343447) (lf 94567328481304) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834533905444192282) (lf 1117002666804314136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48933972254741) (lf 134702523662358) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 7969849205141493235732) (lf 2007157) (lf 2007157))) (node (node (lf 6375596055) (lf 918828891312324652) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 94564711301164) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117015867454554312) (lf 6051162634893771505672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3277119) (lf 972881985465417790) (lf 1122313)) (node (lf 102816082649251) (lf 918844284206678088) (lf 102816082649251) (lf 102816082649251)) (node (lf 8560262138234951729288) (lf 8486421108292781178934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 57731273252903) (lf 7674701293364533772296) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 3506533) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 136347495727115) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 129757540335786) (lf 1044936278015803404) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1269787) (lf 119855827861528) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 1117015860944044056) (lf 1548445) (lf 1548445)) (node (lf 9003002018649834291348) (lf 101166210785318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130743) (lf 7453178242589612261398) (lf 16712130743) (lf 16712130743))) (node (node (lf 15100780689) (lf 102263909990452) (lf 15100780689) (lf 15100780689)) (node (lf 7822338331541218279556) (lf 918828888695078956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 999920078253867210) (lf 7010429355525432049672) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 972878685588357156) (lf 90117)) (node (lf 2617548835) (lf 112155286732811) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 954857685714108460) (lf 1630279) (lf 1630279)) (node (lf 15101305051) (lf 7969660047360073564168) (lf 15101305051) (lf 15101305051))) (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 1044942878038360132) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 981894675969933323) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 9150539923744552026166) (lf 50032947060803) (lf 50032947060803)) (node (lf 108203214755541699262988326) (lf 7674728314962298044424) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219409) (lf 3457383) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 774704900767711256) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 1035951066443448416) (lf 13893198023) (lf 13893198023)) (node (lf 892973) (lf 7969930265536739541004) (lf 892973) (lf 892973))) (node (node (lf 85231410240267290920763402) (lf 123154631229464) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 7822194192156302082076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16577716441) (lf 1103492970520854566) (lf 16577716441) (lf 16577716441)) (node (lf 13872496543863466164312) (lf 7453223278585886048278) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335429) (lf 3244315) (lf 7453277330577507614758) (lf 1335429)) (node (lf 6778429477) (lf 136347495333899) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 1035927976698888244) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321435) (lf 6125012661583527231496) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155085) (lf 3342667) (lf 7969930296323065118788) (lf 1155085)) (node (lf 130303739125901) (lf 112159246549068) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162635) (lf 954865382295502906) (lf 59928820162635) (lf 59928820162635)) (node (lf 8781695141208057757862) (lf 8781623031379431981064) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1008900880973791256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 101553310987325458780586000) (lf 1103492968507588616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449976881) (lf 7453223277486374420500) (lf 7449976881) (lf 7449976881))) (node (node (lf 1286173) (lf 837755296490422283) (lf 1286173) (lf 1286173)) (node (lf 17248542897) (lf 7822257242551085383708) (lf 17248542897) (lf 17248542897)) (node (lf 1108007568620961942) (lf 1103512762401538096) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2105565) (lf 8781505945485701529622) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7969903258232626429990) (lf 4630585349)) (node (lf 1035927981061849222) (lf 100064618643510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 981896874993221684) (lf 57729796874249) (lf 57729796874249)) (node (lf 15101321433) (lf 828753600028393480) (lf 15101321433) (lf 15101321433))) (node (node (lf 7526974222789667537028) (lf 3539285) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1035944471588290644) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 9150566955237920948296) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 1008906378532012056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107586579) (lf 1103473178103300116) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 12684861589) (lf 1116978478555529244) (lf 12684861589) (lf 12684861589)) (node (lf 13624713411) (lf 981870487385358364) (lf 13624713411) (lf 13624713411)) (node (lf 103972048137830297449857048) (lf 1103503967784779846) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162371) (lf 909828290133966874) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 882806693846089776) (lf 13221798021)) (node (lf 1400875) (lf 981886979388424203) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1117015860944044084) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859779) (lf 8560081958509419560968) (lf 1859779) (lf 1859779))) (node (node (lf 1302667) (lf 3375457) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 123152013983755) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960171) (lf 7453232280287582666764) (lf 16040960171) (lf 16040960171))) (node (node (lf 10256632915856606773254) (lf 102263641554968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 1035940071326973976) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307530437) (lf 1103475378200330276) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 8191237155624174780436) (lf 2040053) (lf 2040053))) (node (node (lf 1826975) (lf 1008900883859898412) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 819749696892747820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1558297154224275482) (lf 7305541231908302716936) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3162391) (lf 7674728330355460833316) (lf 155655)) (node (lf 11476967587) (lf 119855827861556) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 981879283478380588) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101305045) (lf 6051207670890045292552) (lf 15101305045) (lf 15101305045))) (node (node (lf 109960357789828) (lf 3162439) (lf 1071965575314260038) (lf 109960357789828)) (node (lf 59926403964941) (lf 109960491728968) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175256455500754599946) (lf 1008906378800791606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643239) (lf 7674737322161552801800) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3441009) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 900805692213133336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16040714439) (lf 666607519493423112) (lf 16040714439) (lf 16040714439)) (node (lf 1941709) (lf 6272568606372032331796) (lf 1941709) (lf 1941709))) (node (node (lf 120407194837147) (lf 126452897726488) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 837755296490618908) (lf 12819292335) (lf 12819292335)) (node (lf 16577667223) (lf 1103509463195516966) (lf 16577667223) (lf 16577667223)) (node (lf 136905775456473) (lf 7453232285785140805654) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597575) (lf 3375389) (lf 882806693175001126) (lf 1597575)) (node (lf 94569074278532) (lf 900819990360948790) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 1008908577555300404) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070879) (lf 7453178234893030866952) (lf 14967070879) (lf 14967070879))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 7969930297422576746566) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1035940071326973963) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 100059182432280) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 1103509461182251016) (lf 114912724066449) (lf 114912724066449)) (node (lf 7047094321) (lf 6494001592850987663380) (lf 7047094321) (lf 7047094321))) (node (node (lf 156132597514252) (lf 918820090991050763) (lf 156132597514252) (lf 156132597514252)) (node (lf 1548465) (lf 8265042150715703230492) (lf 1548465) (lf 1548465)) (node (lf 66526963769429) (lf 134704134553680) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 7969930271034297679894) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483200005) (lf 3309867) (lf 8560262118987189125158) (lf 2483200005)) (node (lf 2617548809) (lf 1035927979182309430) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614661) (lf 1117004865827602484) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709890961617) (lf 7674593206973476683784) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 139275) (lf 3342681) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1117009265149542484) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301381) (lf 1117002666804543560) (lf 121510062301381) (lf 121510062301381)) (node (lf 991337) (lf 828744804203675660) (lf 991337) (lf 991337))) (node (node (lf 954848892909928580) (lf 109960223064075) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 954865381221548056) (lf 16711622839) (lf 16711622839)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 882806691967041556) (lf 2023651) (lf 2023651))) (node (node (lf 121506572181645) (lf 94561490010123) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 1116978477548732444) (lf 14161600707) (lf 14161600707)) (node (lf 15101272265) (lf 1103509466014089296) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 3359035) (lf 7453340386469849055280) (lf 188423)) (node (lf 10994466657705893576714) (lf 102263910334522) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107668971721) (lf 7379535399074901999670) (lf 128107668971721) (lf 128107668971721)) (node (lf 107598678076773038304280612) (lf 909828288926007304) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 1117015861950873696) (lf 401453) (lf 401453)) (node (lf 6376005711) (lf 981901273710936148) (lf 6376005711) (lf 6376005711)) (node (lf 16040878283) (lf 828759097855049740) (lf 16040878283) (lf 16040878283))) (node (node (lf 819742003734659206) (lf 109960491499544) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844155546) (lf 116554944118808) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510599237781) (lf 1103490771363348516) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 1116987274648551468) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 9150422824656682041388) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610379350171) (lf 8559919828922833928200) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 8560226089090658467876) (lf 548875)) (node (lf 12013854883) (lf 123151745187851) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 1035922479141126188) (lf 15503794375) (lf 15503794375)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997))) (node (node (lf 106507) (lf 3293511) (lf 1044949475108126800) (lf 106507)) (node (lf 90673421184014633310388236) (lf 1117002667811340360) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 900822186766958650) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 8781541966586139164680) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1450129) (lf 3539313) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 85768618082328) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 1103472077786349576) (lf 5436465225) (lf 5436465225)) (node (lf 909415) (lf 6125012668180596998164) (lf 909415) (lf 909415))) (node (node (lf 120407194820755) (lf 774704900767711243) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 1008892084880834588) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577716423) (lf 134702523875376) (lf 16577716423) (lf 16577716423)) (node (lf 136904835801273) (lf 7969786155846221561878) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3522845) (lf 972878685722574886) (lf 1335443)) (node (lf 3691307043) (lf 954863182198259723) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852101) (lf 918844280247222324) (lf 48933703852101) (lf 48933703852101)) (node (lf 1585320401457315920) (lf 828752500516749320) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293082253) (lf 3211601) (lf 8560262136579375169606) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 981901276059746388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 7822338331533634011208) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7047274597) (lf 6493920523659648335884) (lf 7047274597) (lf 7047274597))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 116553870114840) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265082710607389065360) (lf 1103472078054785036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1657384043480219696) (lf 7305658332095684329492) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10537361549) (lf 981870486713761803) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 918820092602056732) (lf 2105521) (lf 2105521)) (node (lf 66526426865689) (lf 134706147819630) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153055660864929980) (lf 6493992588950267789338) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 7453277332776530870314) (lf 10000343173)) (node (lf 7046750217) (lf 900822189115768890) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013063) (lf 1035944469373550644) (lf 119311039013063) (lf 119311039013063)) (node (lf 17248821465) (lf 7305676339897124077576) (lf 17248821465) (lf 17248821465))) (node (node (lf 385055) (lf 3473755) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 119856096378970) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 954875277900152908) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093896) (lf 6051225687487578062860) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 116558702747780) (lf 85770966892568) (lf 116558702747780) (lf 116558702747780)) (node (lf 1414164371814629418) (lf 954873077803057176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698569923) (lf 1103472078725873686) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 972878684514615316) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 837764098019508268) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 954857684640104492) (lf 1613893) (lf 1613893)) (node (lf 136904298930389) (lf 1103509466953613406) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 7305658340891777351716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3506491) (lf 8560262124484747264048) (lf 1237127)) (node (lf 11745468587) (lf 1116994971229945914) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 9150485880549023481910) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1044936277747367944) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3391845) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 126450683117579) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 130857723248842) (lf 882806691430170636) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 48929945329673) (lf 116557292929048) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 1117012562409111576) (lf 12685107373) (lf 12685107373)) (node (lf 9003002018649834406036) (lf 1103512761596231716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 8560226080294565445652) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100797085) (lf 100064886702132) (lf 15100797085) (lf 15100797085)) (node (lf 117111478853765) (lf 9150485875051465343020) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245066907) (lf 6124985639985762959368) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7674638258362913259556) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 828755801064947750) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9328951348) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 918834384642424884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338139) (lf 7674521149379438624776) (lf 6510338139) (lf 6510338139))) (node (node (lf 1155211) (lf 3162443) (lf 7969885260326791331908) (lf 1155211)) (node (lf 97318390292645) (lf 954875280517398604) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 918836585276473402) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 8560226073697495678984) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 819749693805658136) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510223437) (lf 134702523547656) (lf 6510223437) (lf 6510223437)) (node (lf 16040911023) (lf 6493992585651732906004) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043492070650799079562) (lf 85771235524636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308721) (lf 7822239228152575868956) (lf 12819308721) (lf 12819308721)) (node (lf 1108007568621060294) (lf 1103492971191943216) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9445854496202495295672) (lf 936849887629803542) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1089541) (lf 3326247) (lf 7453340380972290916390) (lf 1089541)) (node (lf 127005338427555) (lf 981884783653765174) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166948361) (lf 109957874253876) (lf 48933166948361) (lf 48933166948361)) (node (lf 193520556769360) (lf 7674584199774221926408) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1008922871206674443) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 8265096218100487585864) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121032807) (lf 7305577262904345001996) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 126450682724376) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229187940496) (lf 1103490769752735756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811091) (lf 8191102047635353419796) (lf 811091) (lf 811091))) (node (node (lf 121506572230805) (lf 85770967482396) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 954848889621086236) (lf 5033746499) (lf 5033746499)) (node (lf 66526426767385) (lf 1103500669115629636) (lf 66526426767385) (lf 66526426767385)) (node (lf 210014640521278) (lf 828753601236353050) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 972878685991010346) (lf 11074117765)) (node (lf 7046832137) (lf 954865384644313146) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125705) (lf 1035947767908483124) (lf 119310502125705) (lf 119310502125705)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187975) (lf 3211615) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1117012563415990362) (lf 12819226795) (lf 12819226795)) (node (lf 8117504253868195217548) (lf 981896875664425036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080093896) (lf 828752500785184780) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 84022336846697872777953286) (lf 9060122648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559963) (lf 954875276826345496) (lf 105016045559963) (lf 105016045559963)) (node (lf 12544308436063486623812) (lf 1103496267982045206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 991349) (lf 7305793440084505690132) (lf 991349) (lf 991349))) (node (node (lf 6375858207) (lf 954857688331354156) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1116987273641361452) (lf 55531042054213) (lf 55531042054213)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795333) (lf 3309887) (lf 891820490707484740) (lf 1677795333)) (node (lf 12550791339) (lf 918844284475113544) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769480) (lf 8043735279319965663286) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 56631493189671) (lf 7969849198544423469064) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3539301) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 136348770959460) (lf 3557187619) (lf 3557187619)) (node (lf 14027448523) (lf 1008926170010091610) (lf 14027448523) (lf 14027448523)) (node (lf 130857051963562) (lf 7231979437793722482700) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 32437673631771) (lf 119852807421963) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 126450683117592) (lf 12684992669) (lf 12684992669)) (node (lf 14967054547) (lf 134702523793446) (lf 14967054547) (lf 14967054547)) (node (lf 2023655) (lf 6125057705276382412822) (lf 2023655) (lf 2023655))) (node (node (lf 1843357) (lf 109960223064116) (lf 1843357) (lf 1843357)) (node (lf 918844288368394372) (lf 8486421102795223040044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 999920078253867162) (lf 7231790284410349322248) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 882806693040783396) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 999900283352629284) (lf 155653)) (node (lf 2885984291) (lf 116557292929076) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 8486457131592242069548) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 14832853205) (lf 8191020976244990836744) (lf 14832853205) (lf 14832853205))) (node (node (lf 79174032212100) (lf 3227973) (lf 936857586492899398) (lf 79174032212100)) (node (lf 26941055131661) (lf 1008916276754251848) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 8265123229802647207990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108203214782563847118569510) (lf 7969876220142187741192) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9731940489) (lf 3285391) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 85765396856856) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 1117015860944076896) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 5682272796012252938260) (lf 7315693645) (lf 7315693645))) (node (node (lf 85232590831888008332066826) (lf 9060515864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 774704904525938716) (lf 12819325111) (lf 12819325111)) (node (lf 14967054487) (lf 1103496269055787046) (lf 14967054487) (lf 14967054487)) (node (lf 1693419988264583272) (lf 8560027923010472411158) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1597573) (lf 3277083) (lf 7969786164642314584102) (lf 1597573)) (node (lf 55528894341157) (lf 136348770959412) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 1116992771199516724) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321423) (lf 6493947543058389352456) (lf 15101321423) (lf 15101321423))) (node (node (lf 42334217707533) (lf 3375437) (lf 8560226106682844512324) (lf 42334217707533)) (node (lf 97318390243469) (lf 112156897542155) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 8486457139288823463994) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 8560289124092278980616) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 94564711235608) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 1103496267042521096) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449944145) (lf 7674584206371291693076) (lf 7449944145) (lf 7449944145))) (node (node (lf 15944730714125) (lf 837755301926486044) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 837755299309240348) (lf 2105535) (lf 2105535)) (node (lf 1108007568218308758) (lf 134702926594110) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105533) (lf 7453367393773962166294) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 8191264187117543702566) (lf 1409392645)) (node (lf 1035927981531652230) (lf 100062269456395) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745161) (lf 1008918473160097844) (lf 57730333745161) (lf 57730333745161)) (node (lf 141302345490641) (lf 7010510420318724866056) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046280383705464964) (lf 3178841) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035944469373550603) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 1008916274405441608) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032805) (lf 8559955859918876213260) (lf 8121032805) (lf 8121032805))) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 100062269456408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 1103475377126588436) (lf 1745107) (lf 1745107)) (node (lf 2007267) (lf 7969786154746709934100) (lf 2007267) (lf 2007267))) (node (node (lf 14832345237) (lf 1116978477548142603) (lf 14832345237) (lf 14832345237)) (node (lf 14161584323) (lf 9150566931048665137180) (lf 14161584323) (lf 14161584323)) (node (lf 15101272277) (lf 1103509465343000646) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 936849887898239002) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 909828291610361904) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 1008908580172857402) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 126450683117620) (lf 128107668906181) (lf 128107668906181)) (node (lf 1859747) (lf 855785093397463048) (lf 1859747) (lf 1859747))) (node (node (lf 1433739) (lf 3408225) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 123154631262304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1035940071327170636) (lf 1695823) (lf 1695823)) (node (lf 15906660555) (lf 8560036924712169029644) (lf 15906660555) (lf 15906660555))) (node (node (lf 10671546515) (lf 102258473893899) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 1117004865827602456) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307530389) (lf 1103478676735262756) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 8560172037099036901396) (lf 2007253) (lf 2007253))) (node (node (lf 10671579287) (lf 94567060504620) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 9150404810258172526636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1558297154224209946) (lf 7453115184498247565320) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 7674611236765148987428) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3211543) (lf 8560172045895129923620) (lf 548871)) (node (lf 12013838499) (lf 119852807651339) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 9150566939844758159404) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037))) (node (node (lf 109960827576454) (lf 3211591) (lf 936859785516154954) (lf 109960827576454)) (node (lf 26941055082509) (lf 1035937874518523976) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726957799) (lf 7969885227341442498568) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187977) (lf 3457393) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703188) (lf 918820090991050776) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 1941677) (lf 6493929535256949604372) (lf 1941677) (lf 1941677))) (node (node (lf 102814874558611) (lf 126450682494987) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 900805692213329948) (lf 12819292319) (lf 12819292319)) (node (lf 14967005383) (lf 1103512761730449446) (lf 14967005383) (lf 14967005383)) (node (lf 136905775456441) (lf 7969741119849947774998) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3391773) (lf 891813892429758502) (lf 1204363)) (node (lf 11074289796) (lf 918834388602028086) (lf 11074289796) (lf 11074289796)) (node (lf 57730333745223) (lf 102261292744756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1008928926708908190) (lf 8559982879317617229832) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 8191291226307494019142) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1117004866834595916) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1008908577824047162) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274597) (lf 6051198665889813790732) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 102258474123288) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 1103512759717183496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479568) (lf 828753600833699860) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1279038238836817932) (lf 954848891969896476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1515697) (lf 900805694092541980) (lf 1515697) (lf 1515697)) (node (lf 53332287332377) (lf 134704671424600) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941725) (lf 8560226081394077073430) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 8781623047872106397734) (lf 4630683653)) (node (lf 7046750245) (lf 1116992772206690358) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 981901273039798324) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101305049) (lf 7969741112153366380552) (lf 15101305049) (lf 15101305049))) (node (node (lf 139271) (lf 3359067) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 1008926169741606923) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323589) (lf 9150620998433449492552) (lf 130306155323589) (lf 130306155323589)) (node (lf 860233) (lf 7231799293808627335180) (lf 860233) (lf 860233))) (node (node (lf 116558702747794) (lf 112159246352395) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 102261292744728) (lf 16644513974) (lf 16644513974)) (node (lf 1794259) (lf 1103503964429336596) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635))) (node (node (lf 8117414155484147122316) (lf 94567328546860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 819749693805723692) (lf 15235342531) (lf 15235342531)) (node (lf 16711950553) (lf 1103512764549021776) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 6494001601647080685604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3391803) (lf 7674728336952530599984) (lf 319495)) (node (lf 10994520702001000833034) (lf 1035930177937129530) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 119311039013001) (lf 7527109351664846848054) (lf 119311039013001) (lf 119311039013001)) (node (lf 107598678058756990325784612) (lf 936849886690279432) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 401425) (lf 1117015860944044043) (lf 401425) (lf 401425)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 16040878251) (lf 7453277316283856453644) (lf 16040878251) (lf 16040878251))) (node (node (lf 13745439023113) (lf 112159246352408) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 1035944469373550616) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 119311307415701) (lf 1103496268921569316) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 8560181044298291658772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 1116987273641295883) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 7822320301741961707564) (lf 117111747289283) (lf 117111747289283)) (node (lf 121510733439131) (lf 5534689829625983565832) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 7231916400593078714404) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 8560262117887677497380) (lf 286739)) (node (lf 15235080355) (lf 123154631229492) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 1116987273641754668) (lf 13893165251) (lf 13893165251)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461))) (node (node (lf 221195) (lf 3342663) (lf 1044953873154637912) (lf 221195)) (node (lf 11068532859376786292748) (lf 1117002668079775816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698520779) (lf 9150485882748046737466) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 7674755336560062316552) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (node (lf 34638307680295) (lf 1035913683047514136) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223439) (lf 1103473177297993736) (lf 6510223439) (lf 6510223439)) (node (lf 7449927759) (lf 6493947549655459119124) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073901723) (lf 774704907143184412) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341497) (lf 85768618278940) (lf 12819341497) (lf 12819341497)) (node (lf 14966907031) (lf 1103486374122078256) (lf 14966907031) (lf 14966907031)) (node (lf 9445854497302812360920) (lf 882806692101259286) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597587) (lf 3227943) (lf 999900283486847014) (lf 1597587)) (node (lf 3691372583) (lf 954863185889493046) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874309) (lf 954873077803057204) (lf 57729796874309) (lf 57729796874309)) (node (lf 193520556818520) (lf 7010501413119470108680) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 112710479126669) (lf 3244369) (lf 7969930299621600002122) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 981901273039798283) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 8265060189303468556360) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121032807) (lf 828743704692031500) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 119852807651352) (lf 105015642841239) (lf 105015642841239)) (node (lf 941365585509941392) (lf 1103473177566429196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 7453232284685629177876) (lf 974947) (lf 974947))) (node (node (lf 12684861595) (lf 981870490002604060) (lf 12684861595) (lf 12684861595)) (node (lf 1153025970829459632) (lf 9150503880653881835548) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 66526963769417) (lf 1103496270666399806) (lf 66526963769417) (lf 66526963769417)) (node (lf 7449862207) (lf 828752501724708890) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 7674638261661448142890) (lf 11074084997)) (node (lf 3288637449) (lf 900822189384204346) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035271) (lf 1117009263874179124) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248821457) (lf 7453250292487068925960) (lf 17248821457) (lf 17248821457))) (node (node (lf 647199) (lf 3490139) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1035947770123173978) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 8486457149184428113996) (lf 121509793800333) (lf 121509793800333)) (node (lf 16644907238) (lf 6272586616372495335436) (lf 16644907238) (lf 16644907238))) (node (node (lf 1237015) (lf 85763786211339) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 1008916274136809496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698569875) (lf 1103473178237517846) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7305766418486741418004) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 900814492802809900) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 981879282806980652) (lf 55531042021443) (lf 55531042021443)) (node (lf 136903762026697) (lf 1103512766159634536) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3522875) (lf 8781623053369664536624) (lf 1368199)) (node (lf 11611234467) (lf 1116994970222805003) (lf 11611234467) (lf 11611234467)) (node (lf 7969930299079227113608) (lf 8265060179407863906358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61029942616135) (lf 7305766411889671651336) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 3424613) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 126453166162020) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 1035944469373681748) (lf 6375989319) (lf 6375989319)) (node (lf 130857723248810) (lf 909828289194442764) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1261021641035644936) (lf 116553869885451) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685107357) (lf 123152013983768) (lf 12685107357) (lf 12685107357)) (node (lf 9002984002601856041108) (lf 1103475378334548006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 8560262109091584475156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843359) (lf 102263641554996) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 7822338316140471222316) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245001371) (lf 6493920521460625080328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7969786163542802956324) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 7453250308979743342630) (lf 1106053)) (node (lf 3557072931) (lf 126452897726516) (lf 3557072931) (lf 3557072931)) (node (lf 1646665) (lf 954863182198259764) (lf 1646665) (lf 1646665)) (node (lf 6510338079) (lf 7969669054559328321544) (lf 6510338079) (lf 6510338079))) (node (node (lf 1269899) (lf 3195211) (lf 8191246189211708604484) (lf 1269899)) (node (lf 97318390292621) (lf 981896874993221643) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 8486421110491804434490) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805189808295) (lf 8781587002582412951560) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 900814488306286616) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 1103486371437723656) (lf 6510223433) (lf 6510223433)) (node (lf 131407076245678) (lf 828752501322055700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8043618172539944263818) (lf 819740903148535836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564857) (lf 8043600157037493141532) (lf 1564857) (lf 1564857)) (node (lf 999917878626533526) (lf 1103496269726875696) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 25502318700) (lf 972878684648833046) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 872488965) (lf 3408169) (lf 7674728331454972461094) (lf 872488965)) (node (lf 127005875364007) (lf 1008906381149601846) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 1035937872303685684) (lf 57729259970569) (lf 57729259970569)) (node (lf 123710025212113) (lf 7969732104954111623176) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1008922874092453972) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 954873078876897352) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032805) (lf 7453151215494289850380) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 136347495333912) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728595) (lf 1103512759985618956) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059))) (node (node (lf 103914386186381) (lf 85768618082315) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570617411) (lf 8486457122796149047324) (lf 5570617411) (lf 5570617411)) (node (lf 12691792317210304249880) (lf 1103509465208782916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018081) (lf 7453232287984164061210) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 1044936280029069354) (lf 13221601413)) (node (lf 1333122667527847972) (lf 954865381221548043) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595147913) (lf 1117012562409111604) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892579) (lf 7453277314084833198088) (lf 1892579) (lf 1892579))) (node (node (lf 1302673) (lf 3277151) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1117012562409111563) (lf 16040452267) (lf 16040452267)) (node (lf 8707800064226900869260) (lf 9150566957436944203852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16644907208) (lf 7969732107153134878732) (lf 16644907208) (lf 16644907208))) (node (node (lf 10256524826167014998022) (lf 9328558104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103916399648923) (lf 981896874993221656) (lf 103916399648923) (lf 103916399648923)) (node (lf 12544308436063486623764) (lf 1103509462121775126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958565) (lf 7453367392674450538516) (lf 958565) (lf 958565))) (node (node (lf 1302683) (lf 981879286095626284) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 6863008545114027376684) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232909840411) (lf 6493884492663606050824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677860873) (lf 3350935) (lf 909834889216999492) (lf 1677860873)) (node (lf 12550758563) (lf 954873081225707592) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443753096) (lf 8265096208204882935862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 61029808136231) (lf 8560145008904202862600) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1117019160485757030) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 9150593986731289870426) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 7453340366678639755276) (lf 1941613) (lf 1941613))) (node (node (lf 50031738724379) (lf 119856096296984) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 136347495727128) (lf 1564735) (lf 1564735)) (node (lf 14564352199) (lf 1103486373450989606) (lf 14564352199) (lf 14564352199)) (node (lf 16577781943) (lf 6272631657866327261206) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843345) (lf 109955995041803) (lf 1843345) (lf 1843345)) (node (lf 954873085387358340) (lf 9150503889449974857772) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 999920078253801626) (lf 7305577260705321746440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 891813892295540772) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 1044936279626416164) (lf 286725)) (node (lf 2886000675) (lf 116553870114827) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 9150539918246993887276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832853197) (lf 8559955857719852957704) (lf 14832853197) (lf 14832853197))) (node (node (lf 900799099506311300) (lf 3260741) (lf 972886383511928902) (lf 900799099506311300)) (node (lf 24741897609229) (lf 109960223293512) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175202411205714526218) (lf 981884781036519478) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777123) (lf 8191237149027105013768) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187981) (lf 3375473) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 819740897712504856) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 1117019159478976612) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 6051207677487115059220) (lf 7315693613) (lf 7315693613))) (node (node (lf 85232590957989897410068490) (lf 6711083019) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 9150359765465805717532) (lf 12819325103) (lf 12819325103)) (node (lf 16577667271) (lf 1103500667102363686) (lf 16577667271) (lf 16577667271)) (node (lf 1693419988264583256) (lf 828753600967917590) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1204359) (lf 3293467) (lf 8560081975002093977638) (lf 1204359)) (node (lf 94569074278532) (lf 837769595577647158) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 900822184887795764) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321375) (lf 828747002958528520) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217674757) (lf 3391821) (lf 8191327254005001420868) (lf 42334217674757)) (node (lf 130304007577765) (lf 112159514984524) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9150539925943575281722) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1035922479140667416) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 1103500665089097736) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449944113) (lf 7969732111551181389844) (lf 7449944113) (lf 7449944113))) (node (node (lf 1279038238836817932) (lf 900805692213133323) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685090993) (lf 8486340029205837201436) (lf 12685090993) (lf 12685090993)) (node (lf 1777753) (lf 134703329247300) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 7674728322658879438870) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7969930279830390702118) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 100064887078966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 112156897542196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101321425) (lf 7305658325498614562824) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980976582794) (lf 3227993) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1117009264881107028) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849485) (lf 9150593976835685220424) (lf 121509793849485) (lf 121509793849485)) (node (lf 7047258185) (lf 8781316788803793485836) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670533) (lf 9059893259) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1035927976698888216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 8560081965106489327636) (lf 2007251) (lf 2007251))) (node (node (lf 12684861581) (lf 1116978478823964700) (lf 12684861581) (lf 12684861581)) (node (lf 15235326147) (lf 1008892085149630492) (lf 15235326147) (lf 15235326147)) (node (lf 14564368585) (lf 1103512763877933126) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 972878684917268506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3424567) (lf 972878686393663536) (lf 1105927)) (node (lf 32438613270563) (lf 1008908580441292858) (lf 32438613270563) (lf 32438613270563)) (node (lf 119310502109321) (lf 136347495727156) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695883) (lf 3440993) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1035951068658057312) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1117004865827799116) (lf 5436465227) (lf 5436465227)) (node (lf 15906660523) (lf 828755799320117260) (lf 15906660523) (lf 15906660523))) (node (node (lf 12282159251) (lf 102263909990424) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221098) (lf 981901273039798296) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 117112149942421) (lf 134702523777060) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 94564711235595) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 7527109346167288709164) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1558295504352788506) (lf 7674476113383164837896) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 7674737337554715590692) (lf 155659)) (node (lf 15235063971) (lf 119856096297012) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 1008900881242652716) (lf 13490512067) (lf 13490512067)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989))) (node (node (lf 109960827576452) (lf 3227975) (lf 972888582535184458) (lf 109960827576452)) (node (lf 59926403915789) (lf 1035937872303685643) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 1035927976699265078) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 8191246156226359771144) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 981870486713761816) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1712209) (lf 1103464381204840456) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 828744804740546580) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407060603027) (lf 136348502523928) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309487) (lf 954848888547082268) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967005335) (lf 1103478677137915946) (lf 14967005335) (lf 14967005335)) (node (lf 136905775325369) (lf 828759098526138390) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1335435) (lf 3440925) (lf 909828290939273254) (lf 1335435)) (node (lf 94569074278532) (lf 918834388870463542) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 1035930175722176564) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 8560226107782356140102) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1117004865827602443) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386436) (lf 1035930175722520634) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 109955995041816) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085524113) (lf 666609718516678668) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657385143260479536) (lf 7010510426915794632724) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 156132597465100) (lf 954848888546885643) (lf 156132597465100) (lf 156132597465100)) (node (lf 17248493745) (lf 9150485866255372320796) (lf 17248493745) (lf 17248493745)) (node (lf 66526426865737) (lf 134705074077790) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 6125057707475405668378) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 828759099868315690) (lf 4630814725)) (node (lf 3288653833) (lf 1116992771199516683) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147973) (lf 1008922871206674484) (lf 128106595147973) (lf 128106595147973)) (node (lf 15101305041) (lf 8560036922513145774088) (lf 15101305041) (lf 15101305041))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1008926172627337306) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 8043735291414593568844) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032777) (lf 7453160222693544607756) (lf 8121032777) (lf 8121032777))) (node (node (lf 116558232961156) (lf 123154362793995) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 1116994970222805016) (lf 1531963) (lf 1531963)) (node (lf 1728707) (lf 1103509461987557396) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 909828289731313684) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 819749699509993516) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 900814488306352172) (lf 14161633475) (lf 14161633475)) (node (lf 16711885001) (lf 1103509466550960216) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 3440955) (lf 8781541988576371720240) (lf 581639)) (node (lf 10994520702000933650442) (lf 1035930175722176523) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035209) (lf 837769592960401462) (lf 128107132035209) (lf 128107132035209)) (node (lf 107598678076771388835266596) (lf 972878683709308936) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433759) (lf 3539297) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1117015862219309152) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 1008922871475208276) (lf 5302214727) (lf 5302214727)) (node (lf 16040681643) (lf 7969786150348663422988) (lf 16040681643) (lf 16040681643))) (node (node (lf 48929945346069) (lf 112155286503435) (lf 48929945346069) (lf 48929945346069)) (node (lf 855786745484361882) (lf 1117009263874179096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510330671253) (lf 1103500666968145956) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 7674755343157132083220) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 1116987274916986924) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 121510733373595) (lf 5682263782215928414216) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 8781623046772594769956) (lf 548883)) (node (lf 12013887651) (lf 9060515892) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9150620983040286703660) (lf 15503777987) (lf 15503777987)) (node (lf 8265136760400524181660) (lf 7305586267904576503816) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 352267) (lf 3424585) (lf 1071975470918910040) (lf 352267)) (node (lf 11068532857727317475340) (lf 954875280248963148) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 7822338323837052616762) (lf 13893198019) (lf 13893198019)) (node (lf 128108608413863) (lf 8560199052099731406856) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1116978477548142616) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395977) (lf 1103475376321282056) (lf 53331750395977) (lf 53331750395977)) (node (lf 909359) (lf 828747003763834900) (lf 909359) (lf 909359))) (node (node (lf 120409073868947) (lf 85770967089180) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819341489) (lf 1035913683047710748) (lf 12819341489) (lf 12819341489)) (node (lf 16577716375) (lf 1103489672657010736) (lf 16577716375) (lf 16577716375)) (node (lf 9445854497302812360888) (lf 891813891356016662) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 3260711) (lf 1044936279760633894) (lf 1597603)) (node (lf 6912663591) (lf 981884783385329718) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 981894675969933364) (lf 44535120437257) (lf 44535120437257)) (node (lf 193520556818512) (lf 7305649318299359805448) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 112711552868493) (lf 3342673) (lf 8560262142076933308496) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 981901276328181844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 918844281857867848) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7047274569) (lf 7010429357724455305228) (lf 7047274569) (lf 7047274569))) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 123151745187864) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229322190992) (lf 1103475376589717516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 7674593213570546450452) (lf 974931) (lf 974931))) (node (node (lf 14832345243) (lf 1008892084880637963) (lf 14832345243) (lf 14832345243)) (node (lf 4765294659) (lf 8043735265026314502172) (lf 4765294659) (lf 4765294659)) (node (lf 53332287234073) (lf 1103490773510832196) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640652382) (lf 7453223280784909303834) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221568645) (lf 3522861) (lf 7969786166841337839658) (lf 13221568645)) (node (lf 7046832165) (lf 918836583665713163) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614601) (lf 1008926169741606964) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445746397716005191888) (lf 7969759126551875895304) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81605370723245044590002182) (lf 3539291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1035947767908483083) (lf 16040468655) (lf 16040468655)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638249672) (lf 828747003226963980) (lf 15638249672) (lf 15638249672))) (node (node (lf 30238247673875) (lf 85771235328024) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 109957874253848) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1744981) (lf 1103478675795738646) (lf 1744981) (lf 1744981)) (node (lf 1108019663920054450) (lf 7453340371076686266388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112407) (lf 918828887084204043) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 1008900880973856812) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904298930377) (lf 5460866824533992112136) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 7674593222366639472676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 3211583) (lf 909831590682116158) (lf 1630343)) (node (lf 12550774955) (lf 1116994971498381370) (lf 12550774955) (lf 12550774955)) (node (lf 8560226109437932765320) (lf 918834386253217846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61029942616103) (lf 7453340364479616499720) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 136348502524004) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 1117009263874310228) (lf 7449731143) (lf 7449731143)) (node (lf 130857723052202) (lf 936849886958714892) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1261056275853246472) (lf 116557561364504) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548461) (lf 1035951066443415576) (lf 1548461) (lf 1548461)) (node (lf 9003002017000365523092) (lf 1103478676869480486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 828747003898052630) (lf 2040055) (lf 2040055))) (node (node (lf 1286289) (lf 102258474123275) (lf 1286289) (lf 1286289)) (node (lf 954875284611965122) (lf 8265060173910305767468) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 120410684874907) (lf 828743704423596040) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 828759099599880230) (lf 1138821)) (node (lf 3557138469) (lf 126450682724363) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 1008906378532012084) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087631) (lf 8559964864919107715080) (lf 6376087631) (lf 6376087631))) (node (node (lf 1400971) (lf 3244363) (lf 8560181070686570725444) (lf 1400971)) (node (lf 130304007577771) (lf 981896878281670732) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 9150503897146556252218) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 8191327221019652587528) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 918828887084204056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53331750363153) (lf 1103489669972656136) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976937) (lf 7010501419716539875348) (lf 7449976937) (lf 7449976937))) (node (node (lf 8043618171440365453450) (lf 819740903416971292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248542905) (lf 819740900799725596) (lf 17248542905) (lf 17248542905)) (node (lf 1108007568621060246) (lf 1103500667773452336) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105589) (lf 7305766419586253045782) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 7674737338654227218470) (lf 1409359877)) (node (lf 819750800901554310) (lf 1008906378532012043) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 1117002666804314164) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101321437) (lf 8560027915313891016712) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552966797) (lf 3473749) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 116554944118795) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 9150539933640156676168) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258185) (lf 7674512144379207122956) (lf 7047258185) (lf 7047258185))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 954863182198259736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7231916391796985692180) (lf 679987) (lf 679987))) (node (node (lf 121506572230797) (lf 85771235917852) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 9150539909450900865052) (lf 6644359235) (lf 6644359235)) (node (lf 12691900403601361141784) (lf 1103512763743715396) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2105593) (lf 828755800259641370) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 7453340383171314171946) (lf 11074183301)) (node (lf 1333122666856742920) (lf 954865384912748602) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 119311039013061) (lf 123152013983796) (lf 119311039013061) (lf 119311039013061)) (node (lf 15504007363) (lf 7674638242969750470664) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1117012563684425818) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 1008918473428697164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960227) (lf 6494001588452941152268) (lf 16040960227) (lf 16040960227))) (node (node (lf 10256632912558071889926) (lf 100064618266648) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916399583387) (lf 1008918473160097816) (lf 103916399583387) (lf 103916399583387)) (node (lf 12544308434414017740820) (lf 134702523695130) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 7674728321559367811092) (lf 958549) (lf 958549))) (node (node (lf 1302679) (lf 1008900883591462956) (lf 1302679) (lf 1302679)) (node (lf 55531042021381) (lf 7527091331768779194412) (lf 55531042021381) (lf 55531042021381)) (node (lf 50033349713947) (lf 828739306377019400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899086345) (lf 3547567) (lf 936856486981271620) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 954873077803057163) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 954863183272247350) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 7305793433487435923464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 1117019159478976523) (lf 12550856883) (lf 12550856883)) (node (lf 14966989007) (lf 1035947767908565082) (lf 14966989007) (lf 14966989007)) (node (lf 893029) (lf 7969876222341210996748) (lf 893029) (lf 893029))) (node (node (lf 50031738740763) (lf 123154362794008) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1117019159478976536) (lf 4228341815) (lf 4228341815)) (node (lf 14564352151) (lf 1103489671985922086) (lf 14564352151) (lf 14564352151)) (node (lf 2023607) (lf 6493992586751244533782) (lf 2023607) (lf 2023607))) (node (node (lf 123155906789520) (lf 109960491499572) (lf 123155906789520) (lf 123155906789520)) (node (lf 954875284410613892) (lf 8043735273822407524396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 990912328639266970) (lf 7453151213295266594824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 909828290805055524) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p38929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbca919c11301e948c608f8319233148be01e80aea45b139c03483bb0856101a915c10701e948a632885388fff1ffc06b522792321f22912c56d0bb1488e06e922181de0bca90fc7e3116948763fa80d6a4370d441c1521980d2010c21e808290f3241443c5217a33a208a3e7c01b01ae1f3c3e2521591be212a905c1d3012a482a442c9191109484e116921184160ad2907c12103d5225643e8894a41b070489d520b8706060c904c87b11be209a8d7d1af01ad481e02d82a1240b082c11352038fee035a450c35101ae22840c1520187360d228cbc209232d47fe03480f90156020c8fec7e30fd909a61a88268a2fb01d48be51d58eb64752436c93110d947ee4828848a3f3017c116519180be46428fbc3ad068547d61d68340a3cf04248f351f3916e21f43f951f184d602ac8f7c84b11be1fc28f6c61b228547ae04d8109054a46ca8f4c0552211479e15282f2a3cb0b4c11f51e38f0a47863ce891d126224ba8efc85f107f243c41f51dd80e2476e029917aa3b301cc09091d783be05aa3c3c75b0a7e16cc3c3517d85a645f229dc53b0c6947563b48784a3a700cc010822ca3a324fc467c931119d473e49f893110da471a48fc921123d1ff63fe80d6917724c445d51cd8ec20be418651cb85f20c2a8e4c1e70725471e17e837f06a9460608391809007200c49587e090d71d6c17c835510d624f448d8784a38b140407a51ad8a1a18b2118c105235907ae03981eb0461470e010917a908724a4421408b80aa022a8e0c6410b4120d648c88348fc724643f151bf80d605728ccc06b233146f649e886aa3771d8418591670f0946e602980048fd724ac3f550df8e821e7486f8914a36f1f743dd51b5a18e23c28d9c05b018146c64958844a35f1fd449487e8a35b026c02880c0a357014402981cc8fab225406b87d50ffd46a63fc80d6a34f035c20387f9234b246444751a38776103287fc05521fd02160298084a34302848cfc4fb01e9466e8cd80d6a33b2464407519b8ff6449c0ad519981ae1fe43e5c7cb101e058a8c0c09b03824602405c92910154636035918ca307035c8c187dea32f0b7c03a832b047d46564828824a327016c8c8c209045920864958820911724a4445518f81ae1fe43e5888f0809228641087cf92561fda3e3c185104220943e387cf0fee228406b800d0909067604e819ca31b047c8c5c0d70ff21f2c407815ca31304140425187824205aa408c811120a20da8c2c92b100520e622b859a8fa31f4441c4231865a05aa114c229004608c20d0c09d025206828c1c9290fe9460602c80c0a2ff037c1c9517d841208fa486c56d029d1f5e3eb890ca1d7015c875493b8f721f7649d87dd125b24b43ce517b821a02128bcc09d034145de20185a0a19b1da486651438b6a1474364914290d31d941f786110ae11f6e3ed8868a2af455c43551758eca17243cc5173842608543ab47d98ec6175436887948f0f157446087870fb224928b8c0b509c545be0be81a8a2db246c3ee893b22d71da43dd51698a3a18ca8b3c91d10b724c442d51598f3a18dc8ac892ea2cb1de43b187bf06961e628b1d1190071458602d822aa2bf1dc43dd4865927a21928aec63322b722ec8acc93111c9455e49e8858a2370c3442ec79d223621728aac75b0f0d454e41788bd924222f2466c8cd127a20aa40dc7d91035454602f822aa29f22e48a6c93d1199452e4179149924221723e1c3790f65150e29f854307c2006c44089290f85451e3858607092a13628a2c7b70e5a24ec49e8906a2871e0c8a0c6330a77247c49088e68a6314c4070853aa27f16542c68132a27b01c40878084811701c4238808a8b470f242d1513b8242052289cc6890ead44de89b8ce98d5a1af4674513799ce1ad4672512ba2563a642148e8ca25744ac74d842d1d1544d60a48033045944ce1b9836ca2630374070862ca25f0ddc3d9512d81c203c40ff512b887e109c748408780ee1dec20d400580e2043404340018012001400084e9084e10140ae91299122449e48288108d27106c34486930ead44960f1862ca247039c0768038a2431bfc88fc75d0ce244763ce88f5223724844995119841a083c3ab51178eee1e5288ac7930bb1444e038811508da021a888c50d01e9443e30684dea21b1d2c3a8859e8f371efc3cd510b821a077c0ff5109821a441e0388084a20b04340388467010d236649488d8a20704840a551018c1a138a87fc07108de022287ec64709fe14e287dc07108d2022287cc523111624a445850f785ae1c722d1c0a10a0612722cec5a30e9a167287ac6550c9e1eca322c6450c7a1eca879c1e303fe1f0431f87b2a1e3167c2ce877b21dd43a605083c321d143be27e807708960f0420d50ed83c6191c27f862ca1d701c40888463010d43a625c84fb0939439e3b685b90f0d439630a837b0f65438e30a87b2a1c317843ce88cd21bf24f449650dd842209fa86dc75b0f0a19ac48e88f3926223ca148c29121b31e74429890f1269435e3a390d58e1e434e30687b2a1a31d543a681e503ce0d0a297c5270a5e03d2867c75b0ed21a9435486ab0e2243363c290cb8f72432648d90c7927a24ea862c1310335430e3a8874d0d4a1a7c170823ea1831d6c3b687868a9715242a58038a17f084416c8246a17b1c0425750bb846e09723c1c75b0f0542e628c851d19c5) (ReplayFast.packedGroup 6 0xc2a137c09704dd122e04c848a8f0b1d6c3c247898eb61e222adc75f0ab509b604b826c8ce31d7433846698eba19a2335c75d0cd5203e3b1880e810b01cc04249019242240244bc921112d219e49088669033248440c48f5924223d2476c931125d229e49888a6909f24c4427482d926220b23e4c9190f91231e48c88c6900b2464402489b9252487243fc929113521d643f887490c721fc431485790fe215a420c87f108120ce43f8832903b21fc40e48eb91da23aa46ac8ed11a9230647688c0915b23b4456483191da20c247ec90f120522ae48788aa9133243c44c48f7921e23da3e9c93d0fa5238649e88fc90fb21f447048cb90fa232a45bc87d116d222643e88889193241446447c592561f12441c92b11051e7649c879c926724dc3ce492f925e1e7248bc9350f392456499879c8e83245c3a047d3922a1d0200dc7d300351f363e6801a8f931f2400d47c58f8a006a82fc35103a60b1c1c1504380ea47927e4c76123951f663ba87d89f071ddc8ba479b8ec61e6a7abc11521f91276050849c8193026c06440c58136031211fc075047d091e03a8246848701d4121424180ea0902122c075048909fe04f827e9ddb027c86e47958ec61e522b9c7650ae5106e03b841a82d701cc0b5408d80e20232061c09b0185030604d80c0818f026c06345798eca15e22bac7650ae915c63b285708aef1d942bb408980e202223cbc7630f2d1e663b1879891bf0274862419b813a066a0ccc09d0331067e04e819e90ef044487f484b80ae4412412c075217d035e06b88252076417c1038fc9012a41ac15f91d91eae212c77e80fb050a01140d291f09097187c93e482581ae21dc41290431f82408c8298eed012a074c1658351040e09bc42588df104e3e0a822d119045d410e8219044a30f0a041135043a30e410c7de5187a3b2077c160807303a60d448c3816b0582081c08c87f1049e37fc0d28de4a30f025c7718f35050a04740d2826d23f6060a8b0c073230d209606b88251f82408c82982cb040e01cc0ef816b00420464724482590ee2094822d0451ca9445e3318038a1a7133c29a5045849e4072429c90f10a5209643b80d7104a081c0ef82c100e605ac01081191c92410e1278e2aa083134c87a5009820e026c06180c120123f56387837705613926083809b0fe2068c06180c103fe1c3c3e0860d06ee1ecc3a286f8904b21dc06b8e491f7a077c039816b023200841a881d31b06025c16082551faa40240d18183104a241442482eb04d94026083809b018603040ff870f05561f048694f839f063e2e03991d69f07025408c8121030606947a048778fee035a422c70f0561203e2e791168fef01cc0ef91c28fe3025c0e9835124f2060a30fc05100e6462206bc0d70c3e40ec83582490f9747a4804461f8c3e3f0481190531f2202540e98351023e01b4165820706324a1a30fd2510c3e1f2c12491e91fc51f2e3e591e904923e0a3e5c7cb0492442402a8fb68f970c640eb8207012e01b416083512511187e1608071203a3ef47c58ee3012e074c1a8811f050a09b442588df104e060c0d291db1e69057638784d881af49fc06b87cb204640747248fbd1f16025c1a881d3023e21dc0c38183034601a404b82c1020e3de44238919101e187c82287f102b9187e422892b0fee187a7bcc097013609bc1368205050246cc7ea487786a2025c1608825120a2124137826d0402081414091611fa91fc60b8851120851f2e9389209059602540e987cb06a2081c1378845125621dc90d47cba506414a288c1e30c8607fa06bd27f1ef2176c3e59271204640747248fbd1dc60b0404b835100d203fc0e9828504da2114425892b11be1fdc3f880d7245e187c822851121da410230fc0ff00d20b0430f80d68f9749cc93f809503a64a14811901d1c923e2c77182c106a201a408f82850f9609b2942c1d3012a01b4165928520a63e441a882072513047c943c26f0f971f2c4235285859601b40e9809525060d44103826f108e2464407824f1c32047c0b15283849e3952940c56b02a549fe81d927da0d649ee1278e769ef33de4939cfbd241338ac1278fc09ef33de404a81d324e6074c04a82cb2412414c7c88351040e047c0c39279a3f609ba904c2cb049e074c04a8e551c320d4490d811f2412061a93bc62d24eb15342ff4f79a4ea3ef418c8f78a4eb02540e9927124e7408c80e8f8b1dc60b041a8811f050a061c13691fba3f62092938c3191f22093c70c526f822a14d243dc8df10f549b63d187b1076949ae832824f1cd549a68178f9986323e62451c87d1145499e3f4881f9252207a932c09301f60a3402380aaa4c700d41ff5261813a07a4926525f80ea077c197816aa4bb0b4c179525b83be03d292cc03707fd45ee03a805522f5237620985a08ff7035c3fd890511ba188289ec0552279495e03880550111495628486a8a4a71fec06b525180a201c48c4524f822e13f407a524d822e492e27f80f4a44f006c91387eca49346bc05751c3a38605aa047c057011d201e4828806a48f025c8cc524591161f7a921c06901321f54916524181ae22743fb523f8a1a169291ec88d113b24ac44e488f813e0b4407a47f9822607fa3fac0d70fea1fe449489190fbe223c0418009080948ee089923980ea0b4c07a5237886e148a918c1d3012a48c291ac0e101e6)) (q (ReplayFast.packedGroup 6 0x4bee38084b2a5f3051c2bb52f78a1e18ca97ac19125af15342fd52d5a5ce025404b92d725aa1eca969c095012e0dcc96952f386e61eca0fcc37313d107ce0fc81f301e94bc64398a1f138220c4977c13d03594bae04a80990c06182c97552ed812a0264309860925d72b5c9618ac4905746f441552e984ee1bd2973c6ff15e54b9638189e8a5c720cc3ce52e1943e214c96fc21f052d0d5e49682f9237a0d5a96ed1e10f054b6e1ba8a6ea5b309dc1b352d78eb224ca96ac37125a729bc968ca1f259f0be41ab52c98132024c96452cd84420a5a965d1e122a94b2628d84b2a58f025404981aaa58b04f450f435985fa0dfc1ac52c38a7e179a8e4c2db06c64722960c09909e6226a915c09b24554afe30385fea57b017406152bb8fd62232925c1e3022a492a497c06b125e44a40b152b990161fa295bc65d0de54ad60218425080e4ace9228082a563014406152af82523e2a943c6290a9a17e293dc1e502520662934c70f09c117ce2f988dea1f7015c87d415b83ae0c640ad511787f60ffc23286050ae541de2a686030c4617e282cc12303ba06c40cc4f91858a081c7c84f9981fa012425580ae868f06640ce81310bf1035e06b834720b1392632987b290f311b404648498cca445a1a3c0d7250e035c93d8347058a081c1d083ad24d241da1c1c1132302070402c82a90186054c308876525490d1e1d083ad040e41dc1a383ad20ee081c162835104de212443c81d307060c4c7cc8f4f03be05ac08e80211c914ab630987b2a5570f341e587569143025c16388a0a553194429852a783924a961d983ab0f654a8e27e841aa54313fc2368538a53f15142b850bf855242fa94ec45b011141661d69058a537113c20d52998066052294bc3a70f654a5601e843709564a4e0419291a3fa02b21a3c3471de94a3e0f6816aa51b018c1ff528b8e161be21a3c3471e9d4a260109106a50f0eb47e1528585ae0bca934c35104de49a4424525b80e6496a941c2c9235149a643c83ad20be0c4c8ec9268a4ff18443d9527d86a20b1c40f884303060054137418386a2074c0c1527b81ae0eb48175279871203d2939c2d503de4932888c1ef222149c638e926b8cba1be2927c5c70a8a21a2832c3b708093d0638682b681af035c83280d71e824162924c3c507f9490e2869188867b0cf419a8756a2230b8c8884f4181ae3d047e15237903e0612918c2f906a548be25580aca43b11a4002521b8c2215ca90bc56d07f948263ef880b20d5035e1ce80d6a3ff00dc11647cda37e449c3e651fb89fa14ca156c7930db90aae15682ab0f65072e08581cb09a2030a8f8c6730db50e7e1cf87b2a3cb46f449651db87820fe28ebc22f239700dc1fd50538e16414a8e1c559028146ce0d18150a347068c0a4518985c61c728bad1bf242e061289ac7cb10013d067a080d7226a081c8ba91dd073a49aa8bac2bd073a3bd47a7828501f606940228f90a26b0e74928926aa25700a411351058ada100287fc34f030543f628583c10835437602a9106a18b0edc20350bf89a6031285ec70d056141ae0e8811f237d0ace28580f4855f0acc3d782aea0a7089c10786f8a0771bfc47650238782113c1fe501d80b6041c15581c70181402638587b29fe344743374fe3889e1a4a7e0c3c107f93ef60a48033045d3ede38682b49f2302ac8f7826a9ef304540ff4f4181ae0e7481743c5878e0f143ab493d80b60ab426b80c49273075444d47cb901646fa06bc0d712721f2c7e0893d20a53bf63ee87b6927b41ac10382c706a20c4c0e9893d04dd39de0299106868f06941a34e55926623ac31947cb92721f2c124824f1fc647a472a4e5d822a14ca715c8ad126520de41b8dffa24e058a3e5c9391bfe035c18987cb0492093c7db91e91c551f2e10382bf1cba212443c8249049e417c3e58e769cbb09bc1358351050a3bf26ffc93901ae49446ff8e5d0626414c103906b058e3f041258ff100b6366c7bc81df1dc63d0408e8e489ef3074c8298351058e081c1378847233a3cd47c84dffa4a224e46ff92829dc701640e090089bff24e49288dff01ad38663bf83409bff49ec10382bf062638640ef8249049e38e46918e2b00b640240e08e49023a37fa70cc207057e093c7158e1906a2074c08f826f108e1fc68ce8162868f04743f8433f867e1d3c1a3493981ae0c4c7de903b203a408c1a882c712723b8c142826d109221e482f4f35823e058a49cd03b203a035c1898fbd03a60d447bc893903823cd249ccfbd06a2074c49c8f79820e0b1c7bc893d909221e41c149399f7a047416383510346482a3e3c0990f8d21ae04992488a871db443545418a82150a349c0770d2524de27792428fe30b1c3f84269812e09a249ac101246d24c61659230925f13c48d1492b812647fa494c6ab2255248602f9134923301dc927490f812648ba482c05f02a5020e03480828cdb1d74336466f8eba19ba0c1c095030502be04980ae84d7025c1354185812a06120c3c095030d10260378408880f01bc20340ab812602aa243c099090d10160378404881b01bc206440b80de102a11cc06d0471058e035816282bf01ac0af416180d605820adc06b02b5121604c84848913026424440ad812602b2481c51b21790c3e3b0830e861b1d8418643118ec20c422b0c75f0ac1157e3af855e8abb1d7c2ae430b8ec2) (q (ReplayFast.packedGroup 6 0x4e264938784a70f0b641088240a70b01740625383842e08643ab538191ca18d29bfc20904814df608b8536a5370f0494d537b8cfa102a9bcc60725ad4dde12d9036a6eb042414e80c4a6e7079c1b18198a6e31dbc3dc536f82264db60f080f4a6d7183426187b2a6d3044c9b3c1e301e94d9616882f2a6c713f429a51878fd2461c7cc5361841609fa9afc6ff15ad4d7629f85e2a6a701cc9a9524980c649229adc4a509423ae29acc72f0fae248a959d2b308094d5e76081711d514d5637d870b09394d4e03b859ca6a304540838ebea69f00f49a6c4a501594d2e2ee8484a583017c0a744898fd202aa006c4f3059203f425280ad0fd2210c43f84870912003400c92c102fe09ba9a4c8eb12654d1e08084e72315470e02691c2a68b027c16d80f4a687168c9a0c70b0de94ce616f823ea62f15642de4803887615644018082a5f7046c08f8eaa9007200c0a052f189a614da8c5c06b23154bb6031822ca5cf018c01c52e58cbe1df43ab52df85e20ddc38780b705694b5615e8205050609aa969c4f70cea101a537c50314dd4b462e285cb07f14b3615492c782120312962c1c50f6549be1c282ff06cd2bfe36586c118cd2bce86387b695d308dc8144ad78cb619aa562c681155723844784a1f8c6a23ac4a249c18c1615c24c6c123033105360a98021029907e64c68831012607e44e08095035527a641688e4931b4b9c4c641f983f22bfc37e898d95e61d7449941f995fe1bf450f8ae90c1e26340fc89e915ae025404c8093115a23549618ac50a8a21a42b88aab07a612d257fd33915fe287c574860f0f7a1d8c3e14a1f813202544f48ad70bca453450f876115e645a637f892c931b27a456b933915fe45a42d39307131a04ec50f51698b922b124f4d33915fe18241bc876313d243663df87b29e07151c43449e995e61c344f44a8f8a8e15c24f4c75d0dfa43644f486fd1e0522be2e4933c90df042c29b41f9a6722bfc54788af026a07e43de8ae910de2b142d4916911ca22ec96a8560a2d34ce457f81f90f7a2ba44378ac5151e16a485ac51d0c7529be1e4841a90df07e43d1886f253d07e64578135151e025404c809303f22ba45379169158a184c30289c115ae179446b8f01906606b2537c86f26722bfc5378ac50ae21d3477fc6d70f2929be0fc8ae914de27a4963886f151e4ce457f87630b521ecc3878aab0a622bcc1ec8519214529be437926f1dfd07e60fc8f0113d107e65478a6f03f24ce457f876321431c343d94f01951e29bc43788af026a2bcc94f8ac507b64282537c60b22d22b120fcc8af026a024c04b8a1f03f2217c42c8853237a4b4c4f4870325bd07e68e6831114de087c0fc4effa53e2b12437c8af026a4ce457f87631dfe42d44f4870f1e022b142b792c50f7a1ecc969837310de29bc98b8a1ea58b3bfc7808ac5115e15bc85a89e90e1e4ce457f8763258a1ecc963d2d306f621cc4e08831258d4b165748eff15e642d44f483d3151e1e9435f851d0dfe1d743878933224223b4418821b12124b1c39989c105ce02fc15c4f019dfe42d44f4870f115e04d454792c515d216a49838f01092a2b5a962d16926722bfc3b187bd258a1eca85ac8af07a604d457990a1943e1c1c0498097044a0a5c428914911ea0c3c39e866e9e07024c04b92cc9dff0f4c049809915561c0425a88ab143e10063b0891687ef0fdc0128400915f3bfc54792fb158a22bc57485a901264284968851d1e0612e429850a19dfe2a3c97d8ac5115e2ba42d480991e022aac28b853121693bfe54792fb158a4b5454792fb158a22bc57485a90132024c8508eff0a3a428c25f8530a5c3245c3eb87329e0302640498f01099e147485a52d180ba13141e183f8a4df1d7c04980970e064b8448b48af951e4bec562916926722bfc3b187bd24de1ecc45792e5258b025404992d306f64bc2457d33915fe1ef454792fb158a45a43b18099012a4b149618ad724de1ecc45792d115554bae4608932a5a31ddc2a6862320ee166c248848d083522be04a809901260f5c25a88a5115e46f441992d103562702937ca8f25f62b148b48099012a4b149618ad726722bfc3de870b0c4641dc32b84fb24dd4b1697d8ac522d21d7c46a933915fe1ef496286fd12654b561ed8af2a58b235c43a88d525a945a68b48ae925d61834301860f11a22aac56b89c1117a0f5c29f92c50abd45a604a8099012616a48b492c325da2b5c4e086071556145c1eb84b1115222f49628560a2d3026404988d3115645a456b86071556145c1eb84b0a2d3233c47285a90c3645a297dc0950132024c99e8ad7263a18443058aab15d2145c2f288d311564bea99fc61b0c694cf630285470ae54ce699c891d26454cee39e8668a6732bcc99bc6ff0eb623b299ac8bb11e619a439d855aa66715142e28572a5b7151c2bb52d1a5a24b6a998c70112294cbe38092c8a65b06440e6532b8efe1692994c77f06854c9e2a28574a64b1f0432b53238ed24c863658784a63f182c98ec5450ae54c6e24a9076a63321bc98bd14923994c5613b9132a6271af43c252d1812a025c968531186fa0da2987c607092a17e2985c60926154c364728632a61706442fd45e58c361792984c8c1124a4552983c09501324b0c29f930591a24c0e45e855ca6031da48aa52ff91ca239c45d891f0aba1cdc8aa52fd8a36) (ReplayFast.packedGroup 6 0x218c4e689be81af2564144875b01ae2b94383879d10c6273450a40d792b20a249c881750e82177c540876d0eb6249c06b86fd11da24744d29313154d26963ad879d106605d404d809d01523b5c0be8483035d035e050809f013a1be43a885ff01ad255e86387b8924f028404d8031003e1c2c9e145df92b20a249c881750e82249c30686030f5a0bf43b6875b01ae028404f89dd136226d429f86f90cb2437a06bc2fd0eda1d6c07280a10136027c017809d0df2196432e824701ae255c38480a9122a437c76b88f50bbe2adc56986bd07ba19a24abc9a51536437c29f8a9e924f1eb417e876d0eb6028404f8abd124e181c567853f0df22b9432c870721bd249e0ba89b9154202a455e809b0062007c57283ff07ba3bca3a0c1fb1482249c0fd8abd14820bf43b6875b130616cc4ab87ad0c2a18245508acf0a7e028404f86f915ca19641ee87411182156a4abc379013600b400f809d029e0732493c76d03f60de404d809d0c26073409a8a15239a218c4938fd0851325644ea89d912ae0a224e6c2251f91255e3ad89cd12ae439c48e88ed13bb1c1c4df49cd8c5e1d6c04d809d06f2184c0e68135139a1e744768863123a439c8e6895c939b184c07380d90142026c37e8709134a25de27093c109bd0a264ec82890c5e25dc2d589cc92ef25dc3838ac0939b1d6c050809b139a23ac31d850f2182247447686fd0e1226944edc61509bd0a260ba89d90eda1d6c04d809f136216ac4cd9155123a216c4768fc9051e0a2477349d9933e0de44f949d5834618bc9d349cd8eb6249449990c1273525664e7895913b5265625584a11de925664e7817527222564309860b274d256678289dd0142026c04e8959139a26540be8ed71f863ddc2a293a70b8a27047e385bb02e22754713886908c627642528fc4939b1d6c04d809d06f207ec0e689e3026a439c4e693a1923a216c8e649db939a256417e875b13b616cc09d830d10c2218c46089270aba439c29f93a0a787138426f852907f94f061f78538a77f0c349dcc863124e45529d7c5d10ae14cce47b885e9fa345543c285a70d7a1ad4364898915ea2a2c2d98fd115813f8e17b813706193f7e17b830c9fa3151446ec77b11b93f2e3838a6a9e17182c99949f38eb64e6c4f989611e164e5a241c9a91e0a25f409b8a0e8903120424187ce9f631d6c1bf90cc9e033c043ce4a4b8eda1dac525485d90ba3f227bed2710ded3c8e48e885b1f912a064cd876d043e3f244318927264105d60ba834c93f31d6c8f0932092ef1d6c4bb8a35157a478487349a58e0e2a9a0bad39101ca036400f802f0f7e441c11f89a506f20eb41ce81fb1fc605d44fc8f7d044e2734540822114352a0604f8f2282eb0de41ce81fb075a1efc3b1809b013a05d430987b3039a04d45404f7d803e00bc11693ae95030bdc186914915013c8e7d88f2306a23f4471a824f1fd53c8e7ef8f7d06323f2a540c6fd14bf1d8448a49678d8219aa0bac09b005a007c04f802f013a053c0e687ad0c2a182415a822702ea2adc4be89dd0276087c7838f1906323c7a0bac2f702ea259c52f8a6712e304ec18693b3277905d617b80d9003e441c540886112e2206c4608983157a278c09d853f043e05d42ae81711e0d2a068e6830b150204ec10f89589503087c4ed49718ec2218c540897102762a6c79189da92e3218c4b889591e471c243ce4a8190c2230406c801f220e028404d8a8112ee25c44ac853f043e157c79184a71d592a0643088c1103605d49de89db0102087c5408f070b9e4ee29dec5ad277714fc2ae4fe3813600b400f809d144e25844f98a410ec20be4785830d10c2218c4608fe3029e28d40e685ad0c12157429f8a3a9fc71d8c30987b30dfa1e72785c09b013a04d409d81cd0c2628d24d2c02f005a0c243df9391134a00b400f814901ce00c42e487630a8a1ddc99385a11fc61e52782c0a1013a18149d849a59352269451389f305f20c344308831133e038c06c80a103fe06a40be8a09a0ee28ea4d4c9a91412257409e8976941304e409b8a089353255c4cd813b13612696072802f047e4e4478589a505fa266c18688611036255c016801f0292036488380e3013e02741ce81ff02ea02044d485d727723c12785c02d003e0524072802f047e036488393911e16259c4fc82f7061a218440d93a7075a0e740ba808114aa175c9dc8f09049e3c329dcd3bd02e20c6479c417582ea37e418c8df2a74f038c06c81fe9e1700b400f814901b2038c9dc81ff27220394017823f2776036400f91070b9a4e4407280e3013e02741c98f0b1e0b3c147884f0b813a4ef418c8f0b274d4ef66fc81711eb13c2e0be8f129e0b3c2c1a88f04a7770bf404e895d12fa0c340be88591e0a3c4c8de831906a94ee69c980e301b2180c0ff53b78aba4ed618693b390c6230a7d8c09b013e02747698fb1050a3eca9d8c5470bfd4ebe04d809f075a0aba343c6870ead4eb648b87d70e594eae11682b6a753245c47b8668a74f0dfc51d53a5803e00bc11653a3922e1f5c39853a18142277483b89e2a73f129c2af539da54a0a9c179538990c64e223edc7db124d4e6e3838a46a73314e426f539785f2446a9cac61b0bc54e4e050809d24e947f601e808323fa243a9c8c02d01c605aa9c7c7770f314e363eb8916a6074c0c48a538ba5d6156a96ec75b25b9)))) (q (q (ReplayFast.packedGroup 6 0x1cc2d053d1948608dc57853cf8492092c73053cda6be4ccc18553cb849e05cc78d4e0f9c1e05bc6fa53c98eee4f129e3c07500e601c49e38e0d02e63c229e3c07500e205c40b78df2a78b01dc03985450b414f0e561823714614ede44183e0a75728f411b8ae68c7318e49d3d35301da03a403b80730c5a1ddc2a685a09faf1efc9c746398c72173c7eb4837906e08e29cdc027003a053a7ebc5c9004e00747e88fd72736053c7a8539b80e601c4736933b82da3e6a7ebc7931fad4c4e07480db142b0de40ff46398c72169c4bf87918ede4c4a31cc6390f221e4c2d3898b0da23e0c50a4af395e6238a31cc6390eee029a989c63311c64c36863926f8e261eda935d26b0f6518e62d3897f12b60d2c4af82f70c72239442d830b04462612935c01d0052499e387822ea4c745244734fd7803a00a41168fd6a25f1ecc309861507f12a565488a94a1c718243d94f479e8e37d41298f2aa1bf4ecc8e6504985fe0d227ebc07500e2412486f8fd704a638ea86fc07500e2093412c8e4aa09301d40388e9b2092092c809506180ea01c4721901f04aa3f3a829c24f04963fa250ac96912fe261450a89729fff0074014822c942b28549864fd181da036c29c4fcb8f564eaa7e2c47101193f0e8838023047d3efe3f288910856101400480829f7303f40ea81a50bba48bc9338ecc9f6b0edc21084049f4f053c0a48f778c2615c2550c05115413cd6285841a9df71a5c9bf4ee78e32197434f4ed7898a3b461e1849c9d9b04740d2818496030b0c07d91a895df45cc11f4adf86ea438a569c1d11e692b3e03581d90ff92b2e1ce83a906cd2b06092802302912af62fa85a2858b0b1411c4ab780c20fec1ff856d08f52ac60eb816295430414044452f8b96195c9a9852e953f0dc49374a9b95362a7c589813b17752a7e09b813d16d52a6e59c8b950272314254ac95312e604f44ad4a919522265c09d89ac952304e409b8a04942f088410f8a16950301d4120802f01e929c648e88f30cd1299e46681aa94ab0dc43d94a518a8a292e3bf8756948f1af48ea4a418f8244ba51dc73d061d28d639b8739276d28be2a685f914de1692515c1e12689289e37f8223061e217c43088f7118219ac39d855c942b1bfc2d486bf07b64cd2507c49509c1282645688f893e71c2405489e3922e22ac25b49dd8efe166a4ecd14911ea4cec18649d58c3617824e9ce2b1205273e1bd870f017e0ad24e3c02124c526fe050809f24d526961da895985ce1cba42ec76110b92546721902b084a40b2132c17504ca25443bb826492a31efc493c0a70f32173c36b42658daa25645258265014a0ddc4938785123a23cc050809b013e1c3437c8af5056e196437f821b0cd5249e13280e5005e08fc052837702ea254449386ff148d249e493809b013e1c3452382b5056e0b9c10d872f26be25de47a890a924f028404f8711124d256613280e5005e08fc0ba8b0114a2254611b9036924f1c3437b42658d96099435586cd0d722c0454882898f7e203a132c2650eea1b2c0c0426788261a92132c6cb02ea1aac05381818d822bea0bfc775014f1efc3cb40a5814a029c53b8a270eda4c843ad89d31f96478206bcf8f203e0c6483040a7814a289c0ba87bf12b2029c3bb879701ae29c453589d301ca036400f802f05e608ac1758221046e3f3206bca6713a6039c07280d9003e00bc3688a5505e614e4535822b05d6088428e8ff2814f1efc0ba85de814b05d405287c10bbe02940fd828901ae05d44f789c7014e18340bf8adf1e0a249a0bfc1fb138e05f44f780a10136007c04f802f013a1c2c57d910f0df214a432e8a9516021b4c3588a25045e08947dc40a78136027455880a9014e273c56f40a795f62ac407280e3013600c400f8f0515960ffc1c983dd06fe3bea052c0d7134a05d44df897715623c1456f89ef12a2028404d8091003e027c017809d15f6289411782251f6a3b6c7ff8fdd02fe060405380a504ca099c24049cf82fa3b5a4bbc0e701b2028404d86110e1625da4dfc0d7134a27bc14482fd15961d7c4df89cf0e06028404f870b0df2196432e90df0ee62c024e7c0a1013a14f429f92bf15bd26fe07380d90a6e26fa4e6c28d1dcd26fe0ba80d7134a2bbc5588acb0062007c28d8afb07fe0f7483f49b9844219c24d2c0e301b226940ff49b58142027c37b80e701ca028404f9270934b0de44d249b18a321cb24d2c7bf02ea039407180d907260bcc1da499f8b9e4e3a4b0c9611da212847664961894a129c7d3495981ca120e017823e8513035c0ba8a510512120c51d80e301b24e4c30481fe89071efc7c184828e834d2431a44838906267c4e78a3506f229043df80e701b200c400f938f12c2173c51587410c2a28bc29983f90a2e0f5c83f47418ebe4e6c04d809d039a04d497593bc8907038c06c81a303fd0a260ba828903f6267c0be8483139d177e2e6938e8513028450440d782ea4e44050895905121d0406b899f1482177c504939b0eb605f43ce8833133628bc05481aa9337183449345df9e0a28ec0be84838142026c00f809f013a3efc76b80a9050e28bc8298fb481af4e440ba895905121d0406b85df13361c0c7828a0f0eb61e7443184832399266e3ad80e50136027c017809d02fa0bf47df8ed71eee0a2c3ce887506aa0c6411f8fba8bbf266c4ee875b0f3a) (q (ReplayFast.packedGroup 6 0x3a22a0bc545138150569c48fdea8274f649fed3fd27921b4aa08c02b003a1d941fe540f80560074265856f07f150363d9940b899a14d2a04c027003a1d940a753ff9d2a129c6f353b9862e3d8c35351f1a77247327b4c56d27353d8e2e2939a9c0b107436d46c384462842353c6c307aa0c5c3538f69280e3d8c1ea8aeb083a03b406d807123e21b24744841f0a723a6a361ce050d4e0f543618aea9c0b3da435383d515d6107407680db00e22ae42d794091c0a3a1420f93fe9c0b1a9c1ea8aeb157216bc0389409083a01dc1e98fd1125238143c454098d4e0f545758ab90b5e3da420e93d9084a10ac20e80ed01b614e48514f699ed25022824c77f2091502635383d515d61b2403b80711d22501e20e86dca44b184494f51f1883a4892361cae10d8647c2a02c739061947c635383d515d64f14508877f23aa28f481fc91d10b63f7a685cd0b0882110c8594d0ba156111485743179a160c5c03b80711bfa3da63538f629a170c5c03b80711bfa342c7b3844100ee3dac3218f689c0b247445d85609a1701dc18b8f6b0c8e4fa218bc317083a342c7e8842b1c093d8e040897e9c0b38147ff8f249c0b01d41258f369a17107418b8425085e10ac7858d0b27b23d8a685cf0b1a164f647af4d0b8c824f647b0431780e20c5c1ea85cd1c0610843c58dfa862f01c470286a7062d253e29c8e00862f01c418b84211bf61e2c4bf85bb15d51e2e20e831d9e164f6218bc071083a380c2bd8583062e3c2c3208e0127b2252a18bc0711bee107457593e91c021e2c2748429063a342c8f8894f062e2b9a685c07102060eb46fa431d80e601c46f681d7073a37e218bc0711bee40fc03a8df300e637b46858d0d00ce0c5c18e8e0905ea1a1a81fc07100ea37cc16582bf1bf20e6c6fa431da35246942068017077e0ef48cc831d207d0c5e33e82cd235246942068017077e0ef48cc831d062e40fe3c187d312351a9e038862f0a3a1a9c81f93e91c01500e44891a5224e46a400791bea07f18bc353851d083a03b406d807700e240fc29c8e8aa3f347e457e540188463a0a9ffc5391d314c364c787890d86261281fc6a7083a03b406d8539207d47e63618af0a0db1d443a585a0a07f14741ea80ed01d601d40388e4b207e3a642da93ff15fa3a7633e871d1d3940fe038851d083a0f549128e8308461b7474d500f8bea18b2353c51d083a1a9c986900f207e10941ea922523f140f603a903d075a092483651f981da036c03a8539049640f281fc0ed01b601dc03a8539049640fa807c6a7083a14740149401084a47e407680db00ee14e480754018d4e4c3420e83d5244a147407680db28021a9c01491f8a80314e480553f58cb619a2986d30d085e1a9c28e841d01da036c03a80290a72411c8fc824b20214c361ea940127ea16d42d48afd158e4f1451087670efe29347ef930d10b14fd628e841d27e9500628e841d07aa4fd49ffc5b50b522b1c9fec77b27894fd607680db00ee14e485546a78a3a107407680db27ea1a9c21893fb8a723dca9fcc85b06211a9e28e841d01da036c03b93f88d471a9c3a586a2a7f314e47b353f78c224c729fac41d07aa1b729f9d1410f114fc62179088a7df3f449f6d08527d7109483f53e9883a3f42830d05320c14f9e152822aa7cb1da43db53dd892a1bca9eac70f017e138a9d3c7d508194e861dd8484a31b07448c6538193d628841128af6a56b24748c3c85b06153e5e1118fc89f2b4e843c4494d80e2024c04c894d1bbe13147354947928e462a7add3e31cd126e628e8a3c8f1701dc0388e07085237f231cc07700e601c470f84291c2d1456021808307c6220c3f043df8e0e26e21eac3d5274e18e42e792b512d10f563df93a70c7203b4074807700ea01cc0388027003a4f543c9878b07aa0d143aa83df029e173c2d2862d0a2a4f644a58f5b1f1e107c7344f8f80e2399a7adc43702da3e524a5c07712963b2e21584371eb5252e03b80710f9f37f420f8dfa8a2b2a1453e875f274e169c3b180e901b607fc98987410c121bf43d943df8b924e9a1ead3a70b924e9c9ea879300e200ac00e93dd07aa14541fe83df150a2ae43e78ae087bf4e9c28a86390f263b2c33983df0a3a28a21efc02b003a0ff403b807300e2019c1198e111cce39a40ab84e9076e107c205894b14fa2a1c44683df0f893b2e015801d07fa01dc03893c327a23b2c11b8e671cd2107c5464ecb80e228a43e7c3db1ccd14562e793a687ab18e49ea93dd274e1e4c2d3802b003a173c1fe93e5150a29f45438a291296040435580eb01b601dc0398067003a00a411b8235046601ec127824b0a2a1bfc9c083d50f9e3e5c7c78f8108160bcc44582a5230e3b2a3e7c15902ae1f3a9c0d33527014f9603b93e3885610dc83d53dda74e4f543c993dd00ea01cc013801d1f0e05b40a78f2ca7c31f7c9efc88b08094f7603a80711c854f6e95d80aca7b300ac00e83fca7ab4e9c2e793d4a7af1de41a580a6a7ab1efc31c93d50f2e4f5c2158071085201d4727801d005208b471f8249075a398a9ebc07700e202043668e908f2f1ddc3cb53d5a74e01d40388027003a1ddc2e480a714fa27ec0a7813b27aa3cf46f9825b075a3caa9eac9fb00e200740148a87045a088c6f882531e514ad628e897ea0430edc95a4fd380ee01d40388e471fa6095481053d380ee) (ReplayFast.packedGroup 6 0x384403a8e43063245b27fec2a700e213447b18e6d0852342c15180731c22046c03a8e4302b6252473886430a3a0f548b68aea9c2f03b406d90d28c9700ac00e84d51c2d0a9e268842b00ea0a9c818824b1ffe4002153c4d1084a10bc20e80ed01d6036c03a8ffd2102369c815824b049e3fec83182f3054e14e43258a409ffb10747fe8fff20c13ff6856941101da03ac06d85350a720bcc2658a409fdf046c8df494983b246fa268c0771292134403a902d003a00a4125822d1ff93f4ea0d8fd09edb4cf41fc494989a20eb47ff89488f1707fc309878a9ec7107474ed41d28364fa2747c1fb152939d673a8437087a42ba73ad0990886427a72dc1c70f6538a621e8db69c2f15a41fc4de38c0e137a4a4d09d00ee3f4c1258fee8a27007489544d180ee01c41518e6900ee01c42688e8d00e6385c08d841d1d1e144c7e88e8a8a2701c403b80731c2e0e7473a81d700ea391c1d68e5b057e0c644a481030a26466449880931c5206cc6f14e8f80ee01c42688e8d00e6385c08d81fb129301d403b80711c8e01cc70b80e901b6009c28881ff1d1e0eb41ce865103b2396c73a8e8b057e040c18c84eb12624664714894920920662268c4d10aae01dc03885591cfe394e20e93d889a301c403b80731c2e05bc2d3813501d2009c74e8e531bc61344714819b037e4c744b944d180e201dc0398e1702de04d474e8e531bc6169c69080db003a3d8c06180c11eda134438793f7156605f452d83731f730ec43d944d180ee01c426884d51d1610cc73f4f6da7ee26b27b1c07100ee01cc70b816f0b4e04d44b98ee38c264c72729c07100ee01cc70b811b1ca638a40e891351cbd394e022807100ee01cc70b811b00ea391c0748027033645e40d181411002201440587ed02b646fc73a80cf06c602ac7298285075a396a74ec5a700ee01cc99e859d0c32188c1ea8ab9957216d45634e5f808a06940a04e49805600743059420862f01347dc42a3883a03b406d82a30a720c5a6f3c5d9129f18443c5c5450aed0c5e4a7878b00ee01c418b8e691cce107c73643178f16253c18b890c929703b4075871c921b01dc03885651cfe3a2c21a8e908acb41ec744841f1d350c5e18b861900e6253c3c5894b28160a8c20e80770f2644542b2890c8547253c3c5940b062e03a403b807300e2019c7b193ef1eda4a5c6f38e7f1c2e37f43288e4903b23a2c15184eb1bc6012407e84ab075a396c15f886b0e520a1474986e31ca5379e20e80711bce194483d85cd0dba3a226f3c651076e107c27a92971eda03b407580e900e2019c4a5926b03b239241518de7075a397c7718895081a19cc74e4ee381260afc07d87fe85470e0c8c082a31dc54fbe4a7878b281601dc0388e691cce107c3288e6ca7db01dc03a877b0d494a5e013801d0c96182c307814b129549ae03980711c2a107c70d507b885250024a5c071129638027b6c071004e00743b2814f1a193d8e4a7940b00ea01c47b18df29c9350947244f698ef616924a7c94f1ed210dc3c5940b083a01dca0e93ec929f3da421e8437129e502c20e80771eda5074857503d851a02ba7b4c94f0f16502c20e807720f6507c84c8443055a427a4a7c94f085610943c59297129e1944a05494f929e10ac212878b083a4fbc7b494091fa240f48059425281a0ec493553ef883a01dc9f75297a52e3d7a7b4cfd11ebd38168df887d8c4221f440a494f885610943c5841d129e03b406d85351ebd253e18b86191ed210ac212878b2816107403b8073129e41fc3c992970bb215942d2877b0f26381294bcf632815253e07680db129d3da6218842b084a1e2ca05841d01da036c7b290a5129f3d8c299490d8b4a1dfc1a6478ba816009c00e890d0f1650bc7b49413083a502c4a78431285a4fea1d7c3af252d4fee07680db27f5253e03880ed01b6253aa17cf690856504c21480711c0e3db6a16940a9ed3504ca058077283e3da47b3807700e237f42218f6d285b1e4ca034f699ed2502a33fc7130cfd50ae03b80730ea21d2c2d254298ca24fa2a13c3750335508e4318310a827504ca0fc41d281650763288fd0a827502c03b8071282615b46fb8f4d08563d42a09d40b28263da47a85413a83a01c42159412a83b502c03b8f691e99504e9cd8df6a81f1d543a785a4a81b03a406d81c503fd502e18b861926a54ee63c290b3a2ce0c32853c42d087239fa685c077283e342c2178dc388564242685d0871253110484246a78d4e426c222909e8d4f10ec21e90b28c7b1094218842f21510c5e20e83170d4e4ee44948d0b085610942178dc32846429c31e90a29b870c5c35393b91252342ca128dc2a7fb0c44858d3330ce1370e20e8425085e4ff43e090b11b854ff6a088dbaa16310bc212841d0f6642b432390a69b8710bc21884250856107485b94132145342e18b93b91252370c03b8d0b083a4ff2856c0ed01b6502a6e1c9290d4e0c5c9dc86471b854276173824f1fa5370e3e0841d01da036c03b90b11b8610ec220909d215a503ca12940c92534ee418b841d00ee01c4a0e8929284e4ff4748542780ee01c4494841d284e4ff4750542780ee01c4494841d084e4ff474d516da2da47529fed3fd27355096013801d03860522a11c02b003a15bca10c60d07f1507e03b80711cd239bc2138e6ca83b1a9c9dc941b8c8e4d4aa0cce910842))) (q (ReplayFast.packedGroup 6 0x1e8437e829314461c34385891313962864501885104421b0447a8ad70ce207e41ec83dd13fa1f6450349138dfa024c04b911485271b2c37e80950132024c04b87690e1a1c2c4e58a19140608841498851109a215c48f88f5229a244c3c183df0cd61ccc2d383d307ba1cec28d85e7140e284c50685471381445638689cb1432088414950d3923e4752864c6b304421c1c56b50ad85a609123fac5590285000e3fa800300264aca84fc327048542761048242a1031bfc3345071a6aa1bd2831c755068941863ef808288130edc20450498216031a162c2070589411e02f8150a03b22ec2ae46b78d7e1adc3648d06a01f10ac73a4ccd8d961ae46664ffd987632f409e8bac9fa71b343658cca9fa325dc3974fad820a4ac27d5c29b24093e3e2a385fa931b07a44c64f638eae0f1474ec66100713a561dc84a109093a1e1c9837106d939e63478f349cc706c446f4e538a0a403a725c70b0cc6124c3794b95972a2e041118b84972b087c1108b949c9300941e18fa69c370484194816a9c0b1dec34f4dff84ee0ac26efc7130f7225044338901063e1cf43404ac58cb64d7c3898ac494e31d2c3a2875122e6243616982408f1f01740604653886612ac02480fd09d20edc7da888d234a220c45a83e10b5a148a31cc3b709d23e643f68565a34a1012268ca4103fd0a9e0878fc485471c14334422b8ed6196c5388784840701cc20e82a309a208ac10182a7085e10ac74e8faa854f01cc03881351c3a109c2108e1b1c2a506c3294203854e01cc115820309a210742b2842b08623f441568fac8acb01c41158073054e080c20e93e90aca386a153c65100e608ac03882a71c3610741018565855a18e2153c4d1045601cc101842b08623eb43c9822b09a210c4039842b280e3eb2115c2a7040613442b28425085610c4115878f285a42923c7d429054d1e2e30885768acb08ac15382a3040613443c7878b0ca21344115890d04060a9c2b2940692ff06cc0614565883a01c43c9941d0ac91e2e09a841d01d2036c4bf878b0bb125fe20e80710f2617241ea85650c32143ca1593ed1bbd1e3e11582a704061344151841d0f1e37fc4bf85d89bff04d407480db0f1525fe20e80710f263f442b2478f854e1e3c2e6898e8f1f08ac36482a70b4e0a8c08d84d1026a3c2c4b98789123a22ec3c7841f09d2130c317807112f2188c74381d91c091e3e15385a70d921e244918899054604d4785897308920f6c4c2422b854e080ca16822a898714fc2ad422b84561074153820309a20a8c3c7816d12fe4f642e484c3083a01d4038941d1c9619e48fc44c382da107408d80710ce60ec472490ad09863a5427783bb00ea01c4725839d081a39e444881d7063237fa724c41d28224f642b487b3026a3c2c9894ddf80ea01c44bf8ddf0cf250747254ddf958604ec50e497f80e2507474d478f854e377c2e48203054e377c3c7822b07a6169c03b807312e617344bf83d50c32169429e855b1176239431d4ddf883a00ac00e83fd04560a9c2d38ddf12fe4c344928e1791d618ea6efca3d0545342e3db90c922a908ae26882a70546080c09a8e531e1615a420e941100560074014931307620eb43d983fb0e1e08ac1568429085601d40388ab99c9e398c1248e3e898700ac00e84c307f528f609a8f0a93734d2431d494d8bea066a4a3c7470e861692153c4d1054e10ac2178947040625341d69070929b01d41279046928f506c20e80ed01b614e415182a709a210ac212842f026a107485193d9063b01cc03b859d01da03a44a642a789a20a8c09a8071054e109c21089471d060c74329c41d01da03a403b8073005600742ce865307f2253699e862c863b13441538421084e01c44a3831d1d05251e15182a7026a506c20e80ed01b614cc329c07700e616749fb861907aa2ae42d485af15d50a9e03884d1054610741538e85083e3a6409a8fd10c9e15e474742a780e20a8c69380751c9a080c09a841d01d2036c015801d1fa63a6415381ff26260ec41ce8e7b063244bc20e807500e61eb49ec857313721d34325c75506910a9e20e8e49054604d498e93d884070a8c03882a70406192c0b6816f1cdd192e10184d100e601c4708842f1f39080e15182a700e2134420e807304063844215941d2675080e15182a702da080c03884d1083a3e3c20f941d1cd9080e03a8071054e0a8c0b68e43083a507473689471c66080c325802b003a0c7432983fa863b0a8c20e81350639194e15382a302da127c4a6811b09a203a406d807100ce07fc0d186150ca6135c2618ddf1cd603f405683bb244d251e00e841d00560fec9ec85690052499c03882a7054605b468d8653003a00a4520822e8ca701d403882a7054605b47218d1b00e64c4c4a387b28c9701d403882a7054605b47218d1b083a036c0398045009a012c6ef8e671c66192c80e8e17127a1ecc7368653128f0e9419f8e65063226e2153c4d1054601cc038801d00520a9c708811b1ec639b42748a3d03b2251c72c8d0b008a012c6ef93e71c65342e03882a7083a0a8c7b18e6d09a2107c7338ffd101a46149ec807100e6384408d813501d2036c2ab814103463c2c0ff494780e201cc70880751c860afc0818946947b0a9c03884d11ec639b42148d0b00ea01cc73886430a3a0f545759049147a0cfc1be916ca0930f54575807100e6) (q (ReplayFast.packedGroup 6 0x45c608a9170a99f146c28e8c32a99b146c39651e18eb64782a65c36906d6027ca6354c9813a027c1b554c7860a0c1c01c54c5813a026c0e6534781324d1a88dc7612235530e1b386ed0ead530628d8e54a97f1da49df54bd8efe272aa1bc53d0e7e50daa5dc21f06154d669ac91d4a973184ca54c545295150dea1b8576a96f05e42f354b5827a06a2a59c21f28ed51763b6945c9ec700e41828f62a963089488f54af8d7a52b63b490daa8531514a1454ab82f251ba86dd1d521b6247439e9186a36f186c8db52e38ec24b8aa14c5c9285152a62e485709477452451d46618efa19843ab54a7810205da6a6c75b1a994b2e3ad92caa53f169c94f54a58ea60d9a29dc53b22a912d617b8137096a06b2a51c6050a8e15c499e94a18786527e03083faa4cf1d6c9334d4da8ba245439c8d4ca93b18142a3931180c6017c2bb516ba2d605e4988549b8ec223b2a4cc70711d945c630a9170a92f04ec2ae549587ba30caa49c06307f9524629f938aa66b0f7499a548f82765032a46c1070181522e3a187450d3d41ee087907aa76b4ed42b05463a8c623e2a44c77906960d02a43c2f70ee61f4aa42d3330621520e2fb8756a7171d7c9c54b0b82762c2aa2cd459218152060bc81a8a8ff087c188547d918620740bb547b8ef6104c2cd545f8ed6517aa3cc05b019151de17b830a93af18241ba89d6a847508c3ce547586e24362a39c225062151c628380f4a8df0dc417f838506d151b62d5946b827a5032a34c05b0185518617b9460a8cf4ccc18754658b56503651a940ca8c723042b054158ed61aeca0a53e9827a28d49f4546184360c2aa2fc6af0f0908ae382822aa8bb1d8496552eba5d61582a2dc36703ce066a88ed11d0cd5516617b92b4a8af02f415a54558ef61d5a489c9130b39514e27d8538a8a31dd4354544fa39a0c3417b8c6ea89b05f45d653e9a7d24552a25d449198a16ec5ba54498b6a16e45ab54478dfe08aa97cc61107ea4be2a22c37721b1510e0918148a8831d6c3ae8c669527080c549543f8eb61d84510543d82220222a1dc179259d4d5637f9354a87300d4012814ea86f04d4186543585ee0c3a295c52b01e950ce09d830ca8631d8c3de87b2a85f04ec3c3542d8ef61aa2a14c7770b354e5e3b09396a84b157ca10c8c111f1459e8e6916723a9507e35a926f21a7434c4a0541d8ea21d2c2cd541b8686504e0f294118252066aa06d15524d7247442d88bb24d5502e39f855ca813045429c540591da245448e9149280a1e12a03d2e3035d500632d86ad0dfe4ea2937c76f24dd4fee731872f27f3092434053ef8eea1a7a9f4d3f912394f9e29f89d4a7b300e418393d58aa21d5a8a7c53f2586453c2ad53cd82ce4f262a88132a75f186c8b6537b804a08b29b7c2f1057143663b190d8a2af4b3c8ab8fc8a6bf14a42eb8656a6ab1af48f0534987e2138a81fd03f2181354617b813d216643026a6d1490619352e6a68d4b0f6a354299dc75b0ebe3152986c71326e14bd60ee80f4a5e323b448e91d4962304ec09e8b1093f7080c4fd52c98b5216ac66552b38dfe4ac63b489f8a52f048c0a85295841608b2935c55d0e7e0c32780c75f027a3c02933c769259547868f08788a4bb16ac2d68b3ca45f1ab49e6511780c6445a450c1d311411fd602687f4958b1ab4562422b8d5e08aa7e5c7a71f9519fe3b7867e9f7f04047df5227821a0232580c093160124be0ec892e926f040449b49678dfe259a807c50f201d37fe3868dfe9cbf047472f503d808e40f283dc2d31f851a9e218907a8c7b18f43534a0f8c0e283a528c76514a147e608592f0a26b13dc9bd512f81fa48ba895c2d526dd439e07e929484d30b1c134492b807a24aa866c75b219942fe30593ae93c318244f0509f8c0a44aa7d5c213213d3bb60318faa9d2b139c74a4e5383d2394a4a6c1e912990c76785831c9db318549ea4ed5821e4972731c6ad26bd38ae30492f49577042c85f490f81f2243a544c75b21cd29c63458a7094ff17249e445df8f7a177a2f9c1e90be5072e02c81ca948f0b647764a1387f615c24f0c1910bf9275e0c885fb0eaa0db24c3c5c7253d22a604a8097259d2146286884d85ba03d225ad14b061912ce28d86328803041c063429385261d8437e8e2b0526275c37e92c9109a07ec37e829313ae10040498099096a4b2442684b30e1a127c0a681fd018e214454d83dd135e04dc4ba44b38132024c37e89d7096a0f4c964884d0e1a1eb404a80970b8a15e44e081e32302151c7318ed90dd23b52200c29313ae1d8437e80990126100448b8a130ec21bf448b884d0f5a1e8428786570b8a275c28c86fd0132024c45584b514fe12cc3b08915123e22a2259c3dd096522a655f8a47159110064eb86fd259222ac2004297844a0a5a428c0990126025c75886e91d7912ce2d380990126172c544851907ae12cc45488bd0ac204ec4c3484d93ae1eb437e80990126025c38689e115c6089414b8851109a21548a4914d115a12d41e983dd157644bc2bb8135062144be04a80990a7a151c2f38acca25706447c75115841208fa53fc5d70ba62a241ee8a7e942722ac25949d793ae1c2c55249d794261c344eb4a138dfa025c0498225052e215c3b0879c93af1c2c4eb49cb85fe0d024b3c22312cd0a4e149870d05d6272a489c9dd23b11f6645689108527) (ReplayFast.packedGroup 6 0x1dd4368861928561a92361c94b04062a144ef8aeb14ca2b9c35c8ae104062a145328ae70ede1c4c4a0930d06fa4fec9d586c315894fee03a807306960cfa4a0c65b0dfe24fc4a0894311e624043eb93fa94cb01dc03a86d10d45277eae88ae70ed64c8448d90c7123a216c389930d06fa57744ef8a111f92088c57049df93be2994aefc37125d209dca5255dd8d960bac3819358a5d31c3497455db86921d542d055d98f264d4aae8c07700ea1974a1650798d3641e29afc60d26bd2b163b78ac49f7f13a47df55578eee5742934c0bf24d1510630495569bff0dcc6ff503d81f640f2507c70b141d413e301904e951f181454754038ec25102724c3cf1c91120604c8480a33701ac8cd52c586f24b129e5c06b2805137612593ca89b713743d684da885b012c21683b70cce15641f255d7886e010c041518d812a4632a4cc75d29314bae3af92eaabab1d7447655d385e20bbc07a55d18b9a1e52ae7c0530111573609e91ccab9704548e255c9a2de571e8a591ccab8b0be4ae1c137277d454e29f81390aba454c8b755c185ae4da27cecf531cde05b47ce55bf8c36457a9b7c0b326dd56f602b8004ab771bd452386a8ab73026c05084e09f4318f47428fa11d4156de0b385a12b32167aadac167068956ce8489590ab631d343a78132ab5f041406255758c1255d42ff928703d203d2ad2c1dd22f154061819178a9ef00e40c694caa7ab1dfca805057a9ee4f9a668c5b919a1413e31192d69fcf1dec9ea4fdd813a027c1b649cda09e27347ee4eef81425692774c1ef06d13b7676e90571dde0a1c7fa4edd9dba0a0c1468ee89dbb3b741428fe6ab5b4244525c54d149556ae93b85fcab530b4413f512f809244baad3d46f069956961e18038ab471274282859cab43405c751824b2099567e11b8cf0ab3b0f3c24e533b8ec24cea905c2c72415566e16f8240a4170d4490555998a12106a7d0c4231d19062e0c585fa9eb33e847ac55978efa42443ab5053807e020a72cce591c66414c7e75067843e3f2282dd06720060a0c82d559586521682ac9c429088639a22bdc57b0b064462ac8c77f27a956365f785ab17d942461809090aa130ca43ab4bf397e630442d48c06a9af15fc3ab50cb8a9a55d272cd58d1cb1425e2808532a1230c0c01c508f89fe14ca83cc2e104813f1e7e38b530b7232ea7e3c5b30b562d52685c76921952de63b48d0a926f535c5bc950919e50b36848908f206641e48438e6f212e3f1c166867d03a624daac7c18f0bfd563612a82491c85562e7399069049e40daac4c77f0aa20c0c3ab55878c26152c01c81450ae5561630c90d2a2af31548ab8ca693b702fc4ed558393ba56063bf875506810d5e3b083569f433e840b68e7a9cb3407c8298e58aaff0c241e2400380de000aabec061029d55ee0b4932aaaf3183ca185577824a049c3ab5567aace407c1298e58a4d3185493455758c1217e2ab9c54f07a155c679191d4aadf1d5c09585a0aadb1e4c83f556b8a324b82ab4c7010f394b8638092e0aacf094412d8e428cf719ec3e950d3a1a64f9293cc38724f155960c4836aaac71c343078a40aac30dec05982f10569557eaaf85af0b662c72aafcbed0b762c82aaec4bd0f65556e3bd86a0a16342c418555598b424a3c2cd48ef8eaa4be40c888eea1b7089486d5557832217fa60bcc17044a31a2477c7551e0a23bc2ff55558c4638aaaa9c22117a555463c9900caa9f53ec496554d8eea1ef42eb86d10f290f7e1ed83deaa970f641efc6c707bd55263098572aa8f16e429d552785ee549ca2e520b823a482aa93c5a72a4e15caaa2c77b0eae3a7632f8e9caa8706441b4554187da15da8ebc06323ad178e39f85e2a2d714fc48e891b119e431c8b585e2aa3b1c1c3ae8225122a23d48a48311061604d439e951d0aed54fe2d3931caa7b171c98e553b80c64112a9cc37d22bd54de2098472a3a3186c9ca91d122bd54d68f985229c0b1d4c702553390fe1fa2a98d3b30abd54be0fb80f4a17723ec42090baaa5b1d8417b8915229252ea4abc1352a45241e4ab8906aa57203c3688c60aa5323d47315527826a446aa19c2f72865289e3608a26aa4b23d447355238b924c7250fc6d1101d1eee50f87baaa431cdc2f1551f8a3626e27c9c16d1f2554761e9866e95e72bcc31a48ef8922531a40ec81d11dd546e4bb87328a5708dc34045258a4a14aa159c07705654ec630981912761546609d94e2a45f088c17b922eaa2f146c970551587ba130ca10d4210ce1544e2cf85a10a1218b2a88c519095d543e02c814eaa1b0b84577550b82764ed2865d0cb22a954262db8cbeaa0f16c461c54d58e061ad438994d4aa0b153c20783d0aa070bac39755018a9e1d5aa7fc47f258553f68c2888ca9f745342f154f9a2ba130aa7bc8d1117a130aa7ac8eb122153cea6e94f180ba0732a77c13b223553b630c8e2aa9d7248c47e8680a9d3143c30c8632a9cf04ec9de42678ef6099aa72c41308f5538e17b911aa9c316cca4754df8826381245fc8ab117d4c262d783d72612130a8a0d14122a953760e68107018952f61c294bca72b14fc9ca54db8b5616bc2d98b54a9b31dc43dc54d796f216b42d88cc6a9ab0bac9ac54d38c3645126efc7711bbd43c68ec90f096f32de45ac85a916dd4e6604d80a101b2039c9cc4969840625a2a68d4c706cd))))) (q (q (q (ReplayFast.packedGroup 6 0x596e26283fe820b11e423d81052cb3133c95e53db81fa2bac25293daacaf1fac056565583ae3fbab29c1012bad59461ec8c40a59333dc9648d04ac9b16bcb26564f998a4b2465e564d8b6a33bab25c5b30d7a2d5ab24c6bd1979591e3b185ad0276318ab22c7430e8e078c0ef859e8a5f1894297564399e216e45b656418ec61d9462a8b6f026e2efab1fc5ab0b662ddab1ecbbf02762e624d4c1350f521eac3b294c5135158ee3568cf8a7a71d0c3a393d2ac6b1b04b1a87630d96319c09d8b7c820b042c082847aac73104cb1bc7632bf958d63b187650d821b2c67b4ac3809a2b0aaadd55b285a104c36e56338ee20dfc49d56318e1a58be32e86f4ac5b088cab8562b8c224e6a295c7730a55530e1b285f329854ab63b2837b255958a64c685f8ac4f4294ab6d56d21450cce3ab86a922e60cca8e5c02323950cce16f8333047d5856b0a931cab83104c34f54ad844652b2ad9c10d03fd546ead98038a04f1434ae049e1aa3619c23edc49513c11d9e1bf876d0d761d9c3ed91d49fef143428292b69dd307a47744fdb8a9a56723b3c2370ecd2ae655c8fdb049e092c7fb4fdb9fb60954813506f89d213b48375625806e00bc014802306ea534286dc7690e0e436ab11c7650c0a1ecab10c61b27c9587e301860f033558763d687b10569250e3098942ab5f0144ad7561b8a8a4c742b8961980c244eab0bcf0b0c161714b0ac0610ae10d4e1bf82fd06a5520ea41836cac271d7c3b08b32ac23048c09385faac1f184c2bb560d8d5a1c4c3b79144ab97027c16e95caac17098c0bc835106d6329a834d60b200e41a41249036ac17582c12b824d203d582e7f482511f9d548630d90c7229a54843db56098c2215e2b03c3d90545581608a8656ac071d7c47655fd8d9657f2b00c21f0442319aaffd5ff1842087c5f155ff844608845e655fd8d821ae468355fb95f627bc1128a248907120c07a4ee5849e3b92afcc24504820cc48b955f7807a02aaafac11f030957ce9c1827e868f079c1b18346abe3176caf7c5051da157b63458756abd755dc0a455e98fca23242de55e7877613bc20355e5807a020aaf1c7030dfe2fc2abfc0212afd578617e8354aba307a40cc557f806a0feaabcc037006a55faaabc8890fe521e60888878aa8f0dec3869578aa87084416c823eaa4f037c88354bf892a4afa92cc2e1048908be0319259045d52be3de9556a91f04e42b0547da8fa1582a23c505093950fe3aa874f0b3d4efe9df8b230b562c829fdcc07182216b459453bf8b7216cc60053ab8c42061441088daa7371c2c86c53718e262b5c8da88f3134b0df448489a4a62732b41bf8c8a9287152c2b848fd91fa250a978c5510b4146d698691b51cc54b663ad92f0a527018c777486f897e21ba8cfc70b15bd45ae92584fd0b3545560ee809d022a467a859c1ff0c1a4a927d8c1dd0331396e0e48e5a9f47164c2c693829f3f06e40cd4f8fa2e6090a7c4c69725353dae0ec8fee9eab13d47da4f3b89d23ed20a1c80d230a050a57bc09f05b203d2575c4ef07761012574c43b094e4a4a10cc27f04321bca573c1291299200e01f880287330e941cc87b295c307640b14ac3876e10842ac83e09553042c27d84bf0186009424e4aa38c0a3e3a546c6190c692a1632e92e893a71c044e94a7983221d541b44a5b85f252fa524d14b0351290e1ba8368945b11fc3794a29827a3f7a4fac2f906a91d9e17e831e8cf7109485245838c261f0a18ec07700ea01cc7d18f890cfa3e7a115c7770b0608ac51087770efe293417b8a930b8e493c18e8aad026a2bdc382911a8457160c3bd877f0e9a03b4074867b040608ac5248a8d0b8e493c9a98aa90c5a181457887052a4d08ae3a6877f0ef6160c33d82030ece08ac51482f713ea28b44a78611026a15c42d393be945b160c3bf877b0cf6080c1158a790e02160c3bf877b0cf61d3411582031452549c07680e90c0a18b49a985a724cd27d611583d30406511c543422b8efe03b407485c7249e4d4c18e862d026a2a3c1e9822b05ee27d455190b328bd27d6302874d0e02549a115ca2d0456290a33dc6c3143a27c44ad8a89123627ec86385c726a6186493745838eee1d9c361858326a6186433d8a210a76281233dc5830ef61b0c33d89f513164d4c30c89730b561c4c5bc453b8b5614ea4fac6c30cf6160c9a986190ece551a33dc0ed01d2160c9a9862d0ef61dfc3bb874f0d86036c57e8ac72736263c09d85ad14b63d4c989839d2a8607fa2c1c77b0efe1ddc3b3858313ea2bf45108a4d05ee1b0c563943f01d2036c03b8075004e00744c7814f0276296c33d8adb1c5607fa33dc13b0c36539c29f8f3b1ed619ec45c4a5b949a03ac074807700ea29cc1c991cd06fe21647978f55218e19f49b849f58b06169c3bd877f0eee1d9c3a786c301d603a403a8a5b13e2281450e915514ca0de4542839313ea0dfc1a68ae8950b38ac505861b22d5299607480db03fd296e2d3877f14b628c4a47895e94b71d9c3bd8a5b0b4e455448e885b158650cc4c54a5b85ee1d9c2d386c322aa246c863891d10b6160c3bb943f0d6a2994389926f1f62186c52d8ab31c562a547ef4a658ece169c8aa891d10b60c3409d9355130928462e393c493bf173c9a946c394222b8411186ff0d8652bc575494b86e64b62361c203150a1b0c03b807507aa) (ReplayFast.packedGroup 6 0x5bc6189823eaddf17c483856d782263acab62d6c51d6120de089925a906b139c1dc848684af20d47628eb523d23ab412b8014906b5b5c75791e91d5a0924b694015875a3aca008c1d700d60c6400791a9233220d400a8238801f003c0088836840f0aec16982d51d5e3adc10383190472204456956ed9d8e03cc06f84ed09ee13e475f8ebb1d86105c209865d20e2188c29c56eb9d520ce475b56e983b2075475492af1d555b9e75a91971d595b96038810f01e95b8e04b82c723514b9e1e292e6adc33ad41978ea8adbf1ca475956dd821a09546eb56db87363ad2b6bd6d71d8e0b8434882412db3008c88456d7ad9e3acc086808d08de5b563948ebeada75b3c75956d18e563acab67c3ad1d695b3602b9108ad9710ac213841f1bae3b044258eb8ad930cbc75a56c789ee102ab62d5432d870cac75a56c188a2023a43bc8772d7f1c9c76256bd84a209241278ec51d5a375c39488771d7d5aee12a8eacad731ca476356b7a55e3aac0e994db873a3ada4fac67d076e13dc206468da63227d2343c68d0d0d3f1e2278e7896d32da4742842b21452da620f84251d3124de49b8fc729b616ec2da8b68ad6b16cc2dc8ceead67161c2be87568b2716342c99172ad6335b46b484ab1a652ef61b98bbca7f74efc9fd4b8382d22e063bf859e96072c0cb588b8302762e02b58c13702722f4a581cb21160604f458c418b8c12062ab57c61509b14d6e9ad8f5e9edf5abc7b784a71d7d5abe25584a11d794b4e1db92d2ad5b347cb2d8d22ad475a8c6d651fd81f247f2b55c05902a1596e02e87652cb55aa645996a7913a121ab52c06102a1596e1e1965aad471d646a4569b8eb2373a6c6cd8d0cee19e46e34d8d9b1a19d46c0568d8e8a1d0cae0558b9a4e1d646864ef1a3164f2c772c01708093b7e1269007206e092c739424d9dbe094c1268e329dbf3f3c12c8e42977b44cc0f38366972f2c545de813b172d37ae6f58edf1bba09446ed4edf84a6096c76f4deb9de23b946f55305aace562a7a3c55b218e1cdc3db45e18a7e4c142f04f3d8c5a56ac07a4e419e8e3904703824f1e793f3609781989c835a341288df295732ae47208fcd2d362ae47208fcd1c615a8608895cead3f15642108b52ad3b1ddc2e487949c832ae412b8259049a3902b4dc2511c5d5a66215841f1d1117a6087808c898313042f495eead2f008c01b83fca8ab1514a2a56958a3618eab49c13d223506063658180ad23413c0ff568f8136027c7db55ab81ce038c050809d2b551e9604d809f0f421e9415b568d84a6096c795568b86e23f724dfc70d137d439638790e4814b0ddc1b880a49d0f05b47a44e758d5610c473a41819d0e0602b44c16d1e5d3a1e35593d71d0e05d40bf82649d0f038c07286ab27ae027c04e96811d0e1d3c1ce80a69f9b094c12d82591f995a1e3f69685a34a2baa749c6791d255a0e1dd84ef08195a0604f809d2cff0dc41b546018a9a1802b3ec037006a0c22ae8c0350aa64afcae885f8a95b1b14a5648ef8eca0644477839906d159ee13b83731bfe0adc08480c2acf31d946cb90231b3159c669596711b9559de17186f4acdf59bc62a5675821a495ab39c619261d2c1e5958b3f027a2c1ab38c42b1b8959be1ee8c4aacdb068c9ed566baa86556a7e5c7490f5600bc04f801f01363f747e580a4acc711742d0466da30e1cf43365647820203fc6ce56358236057ab05c59508e94e263b6938928ed57a6633822117b5569e62f822117ad47fe03191ff07f9554e111821f181d1f663ec84b694131c1425b8a090ce1504639e830aa7a71d8c36a512188aa1b7265dd5e9010532863b186dc9353222c46247598b4e1d64b1a91210b664f4c2dc89a90f561d943d38ca124a247a4086808d197650440fd8a9b2c8a14bc07995532ba60ae2aa9c765172a04dcaa954118eca33bc8abc223189d32ee086808d2cc6582a650c5a70eb258d489085b30b7616e40b987430ec61d943a38d1b1a560d348ab941103f632ec6778c4f2b4e11d42cd90ed2c5a3284b20c19128dd569e3b184130da95046b1a875902e634ac0b78d0f1a36169c89085b30b7616e43d487430f3e1d943a394110b36590409b8c4f2b4e30d2b20c7a90f3e1d945dc8ba92b4f115432b51578eb205cc68d83ad2c6a34ac0b78d0f0b4e44842d985bb0b721d0c3b2874722ae2a6ca08859b2046113c0318c350446344aa08c1df0ec61d94b208b8f189e188c62694112b4e34440be8c28ac831d9454d81df0ec604dc5dc8623282258b4ad38ba2a2af1d940fd8cef189e088cb35512182e604d43b187652c8207ecb23893718aa33dc11181f722ae44841d6960b1a3e59ae689822900c608b401b820b139e0ffab05d10723d2015c6b451578eca1d8c62a8cf704461eacb318d1b1a260e741d68d1d22ae06cc9038d112c16345a8abc7650ec6315467b82231a2608a43d487ab0f4e073415a817904c609dc8ab5663a4a247a46998d7108de11746b686531ad55906b319640a24336c46d38d1b03ee43ea3acd6350eb21d8c59e876516de15645be8223224159a69598b388eb358d4b3587592cd159ae3b28a9b16d616ac0fd8b74acd31da437f91e2a48b49145755667897e042c27d8534accb09dc54f452f8f521e7c29780f4acc71d8c2d9813b02722e62b30c62f0a6d597e4458880acbb13a487cd0f915d5)) (q (ReplayFast.packedGroup 6 0x1a1e0bc815b0d0e00cc34a87f08d0f001c75d806d006613dc76382e10d0e091a0adc03302b60b7cb61823e82b701b40bc95b10066056c8cd8eb320860c0c8fb415b9d6e056c762868b0d221a640038ebb1d8e1ff627b87f180da3aa404a81d10fa704648c191988d33001c75d8ec709ee01b475481d1012a01ac8c18119006a00cc18987fd1d66466c11f9543240603cc758882106a2061c2ed907082b705e40038ebb00da009c01680150d56056c1708699077b139427483bc8d3301b400381790d56056c170831b1d52074404a806b2306494c89387d315a5056ead88e050d3e1d44099400782b63abc0368ea9000e057e0af8eb489170b5418ac24f1d65056e0ad8007062600cc34d869720865c0a11cc06d1d52009c016801524e6045c75b923906323aba0adc007062601b47548eb502b63abc0afc31929b5056e0198242800f01b475491830232001c27285090a0613f47618ebd1d7e076404c96f72331001e01087f1000e3afc0ad943d1bad056e0ad8eb3006a1fc420d824f1d5e1a5c245415b800e3afc01a87f10836009c016801502b6045c48c91c5111e5bb2003c0350fe2106c339806d23065bdc34c8ec30b023b0412b8dd7062a057c9ab84411d66204c89388270fa21f947578083000e08e218ac6991d861604036815f224e4d5c3f289f506291a66b7b80350fe2106c339855100da3aa48c181191a6207642759199012a003c7558eaf025e1a623f8c06d0fe2449c3f282571bae21dc75788271d66466c43d8ebf13ea4d5c22c848a93eb466caeb825b1d723e24762487b88a6115422593571d8a486475c4827806600540ad82d3104d21de12b8dd70fe2449c3f2824f10ee3acc068815a90ef01b41298ec508b2115422793572dfa3afa3f8c06d1d521fc40ec8ec304ae375c0afc06d1d5204642c0935702bd1fc60368ea90232058a0adc06d1d5201ac8c18119006a21dc16b82d305aa0b447638eaf1d6e3ac40eb80970fe246a4b7b8ebf10f6114c22a8ec50cee0b143e884571026375c9ab815a90f7106c3398ab1102320441624877804e00b400a9232904f5c44763869b04811ff616987d380665bc234ed183023200cc8cc86958626090a343c3032791122e12d8ec4825b209c43d831920bd01b6036812d1d8e0b84757802101be0b5c759824f220e375a096d6d32d7a3abc2458dd7006604ac0968d3104b63b1475a832f04861a54af6448b80da037c944432d84923ab439488771d7d0c561278eae80db0c5475b869d1d5e1f4c016869d1d5e01b43fe8ec5025a04ac69886870e3901b603682571bae03fcb69406d862a3adc0368eb5065a5ada036c4e5062a3adc34e8eaf00da04a4755809523061ffc451848b0fa73b1cb5e96db1d65122e272850b0a1a141c75d8ec309163af218ac69d1d5e01b40948eab012a460c0e9831506361f4c272850b0a1a141c3ff8ebb1d863af4451848b8bba0eec24547d3862a1a74757812d025600b469887d30d0e3b143fec01504a2094c75996e51bad1f4e38e8314877b4d4407a431b804e00b400a80f72dee03d42808ebe862b009c01680151d8e0c5407b96f701ea3afc27f9342862b3b1c0948eab03a61a74757806d012a460c69796a9227e1ff48d487d1234a5acc75d867d13ea44d42068eb9083a00641df83bd04720c6c18a95bd1d6a1f4c6eb891b085e10c404087831d823b143c98b7ead6716549a156a98ef604b40958d310cba1d5a9a1c7b51d8544fe095812909f213dc761913f1d751a76b6493428d331a6434e8756ab2300cc1205183a3065aa47a083031a620b3c1638ec71d621bb4ac856a9a3060aec9a1c033047d460e75782bf1d660b2c2ccc3a11d6d084e69885931d86084c10a96b31d8218c476382111d620b2404b84ed2dee00dcb89841b1f12107422e8eb91bae01a4b5493430a9a45cc2cc8ea926ae07648c195d6ad5313b42878ebd1ede5c341dc96a8ae27140c37d571189da13dc2798ebf1d763af40508918ae1f13b416791a8ae1b5bdc2878ebd1ede139c29151c585ae4712b84d7091d5e5b3cb85d6bd1d655c2602183b709ee10843398407112a1f9c8d2806f0b4e0eb475980ff04aa020c7569357232e0cbc75b95432d6e5b8c7585707a4be3ad2b82c67308155c0e7598ec50e4e3b1a9e5d3cb08095c06088808cadff1f4416256fdabae3ae2b7bc1011f855b8620f9064802b3f0c00a8eaf2d8b093cb6952fb897214d28cdc0ff1f87095c6eb4f41ad863ada03fc6970481005606e80ef1e8200547e1807f2dc13d0603f8ea901ba03bc7a08dd7220e008cb64823e9e8301fc75480ef2dee3b1c75a8f41065e445203fc0ef00fe0c4c12b8dd7002a5bdc0408ec71e8207740f1820926fe4bec76190790ce63aec57084f52df501fe06e80ef047e008c104807f220e375cb7b8f411d8d01fe12b801581de01fc9bf801480ff01fc0ef8ea880ff5bf476286911d8e1a5c75d84f71bae01fc077823f041200567568dd71d6a095400a407f9d763b1c33981cf0626058440a88950816103403f8013002e466c16782c92d8a3adab7ecdd704b65b4a7a0cead04b209547628f411d655bee40a889508155bde0ef8ea91d6a05549ab96f71d8a03c406e83ad1d661ca475f96f988d648a2b7bc72700293d0606e8691250a4e1c1bb8f40adeb004c758840d0ce64e1ab79c29b05e5) (q (ReplayFast.packedGroup 6 0x93c11f8eae800f3adc11c8eaf002a5b5c00380971d6200549a882571bae096c7628211270d001e0ad8ea903ae005407b80df04ae375c03491a9234a08ecb6780071d663ae412d82551d8a3ab477d937f1d7619cc109423ba6a20052003c2571bae005406d80d9000e34c4b678eb31d6a0c9c19896bb04124b9a11cc2572d8a375a0adc01502263acc0ad80072e0d081e27d8686802b5b4c00a815a806317ac0cd4015ada600c41708ec72daa00c41708ec72da6095c6eb801504aa3ab412d8ec51d6a115423584611d763b0475c97090629005601882e11d8e5b4cb5f96d31a62005475d869725460f34103909d27aa3eac75a420784ae5aec6eb4015802a5b4c12b8dd704aa3ab403fc20925d9005612b8dd7002a00c41708ec701e65b4c12a8ead1d6a0c543c986511bce14ca00ac03105c23b1c16c8eb1012e0b7c75b82bb01e65b4c345823b00fe3af43438eb9076e005203fcec71d62025c1dd80158ce613dc8cd82571bae01a400380151a6209547568eb525da3ae42129709080e3b048d282392352075c754403180ea5b4c8cd82571bae01a400a807f1d7e468475e809900623aec27783bb04b609541038ead1d6a3b1c9bf9197222a0cbc16186731d6e3aa40eb93a6806301fc75f8075002a13f407a803103023b1434b8455254501feb6982e700fe5b44762407fada601fc108c6912d7101fe03f8ebb2da60b9c00a96df04820844540407f8d2e01fc34b80150a162a02098c535026214e43878a408d0f118497d4599aa8645f415b42b385ae0aca2c9d1730481122e02b9106881b0b44b7943bd88de5c0219dc50705ae5b9218dc0572439084e274841f2189084676385071d7a143476196cb0776026403796f709ca084475882bd231e5ba40ec81db2dd501fe109807e82c30054284816105a6044c54041618b0214246988eb30b2a164c754935713ea1f7c405824304820c4c16f816103ae3ada18ac4f70586466c18d8eb1012e0c54760842f232e427475b832f1d524d5c0eb8ef086374e1c18ad6bd1d5d08e60b5857f0b165422103d6cf1d663b14280801504ae04546eb824f1d5e0b843488a80830f045428096f882c70f047e3415f822e0ebc38782f2826314d43068538825b1c3415c400f822e4712003c0071d7604b4755800f09ea13bc2748ec31d7a3afc008c5f521d9003e0088ec702623abc0078ec3004e00b412b902700db0c546eb40118022003c76181631d6601b475481311d5e057c8c180071d7619f410341638262056e0ad8eae802304c475780071d7601b4754918302c6061c763867d00223adc16a970a82c703cc0988eaf001e3b0c0038ebb00da3aa408c80cf2dee466c75f8eb304720b5c16881631d8e3ac4409867d2dfd061e0988eaf00da3aa48c1811905c60b7475b8eb103ae0c64923413184ae375c19d867300da3aa4035818705a63acc8cd918305b23ac404b82df1d6e075c8d491a5025a3aac098812f000e3aec698840b0ef610c418d433b830e0b4c759919b00da3aa416f8eb703ae0b6475880970d39061e0c380071d7601b475481190066095c6eb842b2b2219cc2058891224e08fc1898ab11e810c6e3ab868b1d89091e3178522830f003c7618027005a492c75f415f804e00b400a80f72dee03d427f8ebe801f00cc0078eaf02be0b7cb78800f1d5e057c16f806d1d5207640038ebb025a3aac098812f230604640198d3115c2205444a81872332025c04c80131d623af42068673048e1bc419d8756830f00cc18d415f801e3abc019815f030e466c75982d306371a1c3398240830f3adc0c380071d7604640368ea902be2b8440a8895233a003c75781d9025a3aac097806b230600cc8cc96e300263ac420682d90ce64ca41234187800e3aec08c806d1d52057c5708815112a46740078eaf03b201ac8c1818723325b8cb7a4187825a3aac0988d3123363acc16995f90ce61a1a0afc00f1d5e0c4c03680070c3204b4755813100663da4121400f80da3aa40af815b1d66001c75d81871d8e19f418d806d1d5207648c181190d0e003c8cc431b80da3aa408c82d105aa3ac475b831910222b82103c0110b31061e0ad8eb300da3aa40ec918302320b5c18d81870d3246620c3c09701323ac43778ebc82b7093c7e1412d805a081c759812d004e00548cd818701ea001c75d815b065b13a49a8415b82b63adc01682071d6604b4013801500da05e401a8021065a0c4c1c994c727910cb604a806d1d5207441038eb323361f4a0adc20702b63aca103c2071d8e009c016801505ae0c6c9198187840e3b1c0368ea903a202540038ebb00d6460c27285070a021ffc75e8ebf112a0eecb65840482b704b48cd815b1d5e01b47548931000e3aec013802d002a0ef2096d19b040e3b1c0ad8eaf00da05e4ad88ea903a2001c75d8119002a0b8c16e8eb71d620c641a8812d0fe2061c27a84e90bb63b0c75f91ad0aa24702103c15b1d5e01b475487fd040e3acc8cd832d0d2a375c18c848b1d6d081e3fe80071d76056c757867d00da3aa416882071d611ff60038ebb02b63abc33e806d1d521ff48cd86870d323aca3fec15b1d5e5c2c0368ea902b63abc34a86999d6a0c641cd8eb68d2b001c3fe8eba8d0f001c75d806d1d520464013802d002a03dcb7b80f51d7e13fc27d8ec3125e3af20adc03302b61a1c8cd890d1d65) (ReplayFast.packedGroup 6 0x471aac8c71325e553be17c94eea96b1d4c1a24811902233462d98cd097472e8c65a85ad16a12e8e2d485b116bd1a561ed86949697571ca5a4b0996962e8c09d8b08969704f409b8b4a85971bfc5b042c785960b1c80d53c584564f12abad6112131555e82c904e9f3f3e7c2ff554f86fe457a66cc51d0a32336299ac705266938461818e10aa8310a4b4c54558eca5152248c4912ba1547e37f960c8d8b1b14b16536f86f24dba9bbc24f26ed4e8627793a0a87b114ca1e5515894220d2969c60b25a53d060388f40aa1313a4b70465f8ef6197a19dc0a1067554063089540a9ef03e4af2486f89f621baa6dc16f1ed52bde03a8af6a6bf1ef49af4eb783823adaa6bc46d2d413aee0d88ebaa99b1514b0b41a183ca0682a44c10b2cb118e620f8638a90b0dd4a7b54718a9a55d2a2bc7052a290a5e38382968cc30c0433043cb87820f2c2bb543d89fa466a43ec87d1fdd213637986f90a162132a13c37129954f76114822d0416587297dc107257947ee3ad876118b9458e22591fa92ff041c4bf509b80be458a84cc149029a01845475063850a57da5b4c05d078613141fd41bb89f64bea018c1e9024606ec0184397872e0e8c3d9474d8e9a418a3fec7fd16d210bc21384211d051ff63fe9099087610cc7455099a132110473f47fd8ffa426a7adcf5b21094f2630585d30f7a195a39cc2df04891cd63ad891711da23dc48e87850e6a1ce4334911b07a604d42ba53a78a1e11fcb57536d8b9207b47c153678e264eb29abc70f06ca515ca63535188b239e29a5c613130d241e389890691332264474511585c2445214cc85305314d0e368817e9e07175478153338e22434a981c5f30b414bce38094cca5c3575447286368fbb1bfc3ae87dd24dd4b76389894124dd4b4e2e98572a53b05f4aa74ab18ebe2ac2944c4130ef615142cd52478e064b62878c70f25e514ae32d852aa1571c0c48a49c1a1e227023fec7fd215548e6b0285350cad48ce3359333230548be3bd85a0a43b38640b55217aaea126407a818b8c56062a754c2eb1d5147de3ae875f1979478e0958308a38b1be48e0c6f323770b7438e4907920e1cb234ec7130d3915c63088570a337194472e519980c2485a878d0f10cad465eb3e92aaa31f1684090955891fb1c4c98688fd0d0144160309104a3070be41875175a90a2b5a731d4851cc50d161a1834505be164a89fc619154544d62e49164a18b04dca7150b38e02547a858c65b0545386e3af930283db151498e857100c20fec01a83c70782166c2d081ed02d6386c52850558eda41463ad91e29643146c9704b1da0a22c8458e9054a0bf088c7f94b1d8b5a2c72602c54d261d2fb648589010a552c762d38b1d0da22c945939165163648bc58c4b21a0a2169c5f690550da245946018c0517c2196c3b9823716422f4c111896705ee23c447d886510c60c8c0b7830ea0ab18bc9fd50518b5216dc5904ff980920f84aab80ac9fe71d8448b879d11ee218ca08866a9fdb0cc43a894be9fcb16e49804f239e464c023eac06f0fa93f867e78ff906323e027e8c46b0a613f1e17c90b09f87044c8594fa58d2249622f1c6af0ed646ea1aac93f10da233c2f183549f3f06640cf81e90bf13a0674184a51d013e764b08fa49f37028c14289cc9f1330cc5cbc3dd18692db65cb8b6d027204f459d4b6d96da04dc6294f698f8229527a0c10d14553bee44687e1080a03440414ec78b4611d4762c4fb0939200e08e88029d8713c49a54ec18e1a511275fd62924e93af6091819a9d77048c75cc1dd03353ade0838eb580b2030a579c61b15e53ace37c82b70a0e3b5a666c6b719993ac638593dc9d5f00dc13f82dd1c953ab62d592dc9d57199419847d5a5a613dc3ea4ea98d821c0c3898fd121913a7e386827706e60ada746c70125b13846a378a9f070a04a49c3834885470f74151478b87ea1e2a6f3c65d004a008c354823f2a8603cc8384dd78f46138a32fc65f082e1a7a698c6ff295934be0408e7295c3509c1b34ab182724c0a540c035004a0522538ca71176e04dc6264a71827204ec5c849f59822146c5fe49db814201d4170947092b358fcb21492f814214149b3491992320a141438fed09563fca48cc919051a4144255905492333f842558fe4921b1e843d783b4914714a4880487b9f363d440b68e6c90ef1c0437f8cda90530774ad9482785fe5402409cf9d10263c3c0b98e10902705c40b78df690232d6c5af85ab16c91ffe74f8ea30f6a39ea3fecb69086e3a323f8c7630ef21efc9eb916529120d0c1da8a7129ad1f4e0ee81fe8d3b1bfc356865b0e5a25dc334469985ee570a34ac13d21be1582343c11f22e914ce386963105621c444ac44858e1a09dc37c43cd8072199413e8331892a4a2a196c0390a960fb4b0743158c2602ec1fa84e085b31c3c4ed42bf89d6076c44d425785c64db211dc1231f3d08e6029929c842313ac07e84a50bba0614414919511461fbc24280090159058602e8eee82b71c7428386f88213042414e936480db123c00ac70b256d001e00a81131d66001c1608eb7057e3abcb6e96e6800f0054089800702b63abc12b806c82b700549a8815b1d76095c6eb84eb09da3b0c763869b02c1056e1968014800f001c1ce8eb4800f0054b6b800704ae375c12a824f02b63ab41048eae82b7005406f82571bae)))) (q (q (ReplayFast.packedGroup 6 0x1cc18e87690a76186430d839305fa28da190c07700ea01cc190439380ee01d4039861906431d343bf932b073a192a18ec0290d86035c3b6853b01d700a4361861900ee01cc30d80eb06fe298417ec54d044f08ac2d240eb80521b0c30d861901d603a4189839301ae16e403b807500e2342c388822714c24b5ca159059285a29b411b831d2d123912113c0290d86035c2dc861b2182246c432861901d603a418983930eda01c417e83211cf62b8482c942b25ae1d9a06bc0d7075a089a19fc2370d72377a113cac7131e009c00e814f1ffe288409d822681af01d4039807101ae293419f83a11ffe396206bca7301d603a406d807500e601c4189837f072636948148e650496093c7f0939d01ad258e47288bb29ce28823b3c07700ea1d9c1bf8ad50ef6433a2e8c70d0de9144e03b80730b4a38ac3bd89630ece262a113c07500e23c6c1138df3049237d2113c24b04aa3caa014c5d10a2626844e4802903f6270a014c07500e200a400e822701d6036c1798ab90d5607ec4c8899721b626ea4d0c0e9004e587c305860f28de254c4e18997134226b454a86cb0b663e524e4c5d1266601d4039870d14821d243a1899d873a0d222e8d6d10a2607ec4ce451393920d342898985131e34c44ad45138a2627247ff801d004e068c0a485d113ca0eb478d45d183462a442e8931e93cb007401381a30292036c03a807113ca27ac061870f148234341258d4293d72794386837700ea01cc52082b90e921d0c90049e586ee068c06d801d0f5a183406183ad057127267ff96d1139229344af81a300e601c4013801d029227c440985a70ba251ac51849c9abe601d403983a1067d144e28981a3139203ac06d82f300e601c4013801d13d64e041758f7f1c6205244f2898e939301d403880eb01b60bcc55c86ab00e6272450b96dd21b65b547bf8e3112b605b4b6d56dd942e01cc0388027003a0bac7bf8e31029226144f2c16d1e3527264e48d3113c93c6e03a80711e3237c41278f1aadb703ac06d82f300ea01c4013801d0052089cb6a81492daf3cac6fa824b1e355b5617589c8ada34ccc73dc31306992bf603b80750e221c4ca168afc9c3b387418c8e7aa667172cb6a96d126a61864a0f933313155b564c796d1803a01cc0388813004e5b42b69c5d722c94f1e03a93c71e715b460fd8148a5b7181496d4f939f263d12706ce0d0492382a786c17302e23c32b67c4e908094cce03b807326a641b430c9332a7730bdc9dc56cb86f602fc38782b8ad93033c0415209a41253da9e2c5c727891d3603b807500e61d3499556c58ada55f2af9c07500e23962a75c65b29d54fb612a8e4ca66701dc03a93ed285a1aac999550d8cb61ab433454f184fa0db2a00c06129e142be3ae9400a01f1d5c1b295f28cf7403c74d867b215d38163a9874f0eaa1a94a868e04aa831bcc37c82dd2be5403e80795411d215b0e309857893631c044d856bf8eca55dc2b3909aab4f12944875553aaa6569a9e5cfad046218340ae52f5813a4bd232bc79f0f52195a7e9c6c11fa53bc6680861b1a093b6e2818fda904f0a0c76d40139de2004c9e5436f8bea0dba2f8c5f10a0a56721b7c82706de45e2b5ed6fb237d469e3bf85a120da1d548d356bb8d82339a8f9c4e7094a148c8f980aeaa370edc7d451a7a7aa546a7d4c06f09ee469a7cec559009a0f92767c5550aa600e24b0c9611f3a3b3c2558fa8a69b01140d2934cad73078c32b56b7890a141c97456b380b608b2b54c56d02993a1e386866504ea1bd2570ce871cc924e61b982771f6d0dbe570836e90a3027c4284361812a24e20f3c1e706c23f32942c117250a140409856a181ba03c429c54e9a28e53a4987527f8eca49faaf2c37106cd4436af2910c97df16bc2d58beead23015c1ff55ab8a9a167a7f6cccd0da642527a0c179021a0784b4881791e8201c408695ab1fda1d14372860907313fb60bc8071021a3d04ad586092d52028412b8fed2d421bd2ad5c6092d5217fc3a886fb04ae07ecad556a981ce12642fe85ff22221d4437d4f418c120434038809f1e8212642fe85ff22221d4475886f32d431ebc38691ab23ba5372b4cd12920d559f604b82bd23514e8608b8538a47b4e8491e8aeaa3bf477c130546387ba518c151478f89be1e3c26c5659acb2339c3848c14acb31c1c3828bfcac87088c3608fc6ac7f125400a563d8d82417a9d9d3b32775454e2d69152aa0f58fcb1e9507189d58fe5978b370b522cca81dc75d207558f62db85ad186958b60f4819ca94f16dca5353b98eda4ee2a02c51b0e654e7e961939f03594d563ad94048e6b1d6c9aa86ff0b4e1cd2b14c5ab277558762e3814cac2f424401c866514a1570e07e95c2ac23169c98e8936ac1b141c24e4dfd887610846fe4b838c4e2e0a498c4e712613c466fc81711e215816120938705a60aba53bc14d299a0522535ca772c0a1bfc535560583024b62afcc035004a0542afbc6ff0e02326aaf6c76927715796acc906cabaf1bfc82f4b4b82fa04f45a555d58e364ada811c0632045574604a85dd09e21feaae3c65d28a929c65388b67027a2cd2584d5c716122cb2ae1c4a52b85571e09b81391851570e273886a949305f409b8a48ab631b248f050dfa1be4eea524ca4923992c5e58b963d027204dc62a4b1796de2c5c09e8b3caaaf555c78551e5a3ca) (q (ReplayFast.packedGroup 6 0x24b2578c4810a86332c37f8c73187e32545788cc30e6a21647cb473586fe431c8de915f0c321cd4af04af1992a1d741bf8771236e07ec663473582f22a8a2a1cfd31a62120457885431cf62bc439a854398e230ec1bf854322da05e489f8e5a95e32bc46494d319fa612046988e6518e230ec1bf91d50a8645b449281790c3223ac55181fb19822acc99f8cc49a63324c6988c26997f186c662471f82fa4792240c481187e31cc6658cbf0dfe54645ac4481890232f4b248e648903120435e8e65090312046388c3b06fe3a04722871e9d0330ec8b38c6b82762d5a38fd45d0e3e342a240cc9318d6120473dc6ff20a9399637f92d88ecf18543b34e5ba89a3302722d64b2c9138c638c871b01e9379638c8ee70a064ada6f0c2b522325aca6efc75d27512c2e955869295fb42ec86445838eca160a533ca670bcd1cd635e873518312bc639a8c2695c31c2c93f4adb85ce37fa39ac5450e692b562a28a30958f152c2b94ab399965124662413382661e2c01c4aad8e021bfc65b4a97831227c254ac21f044230ea549ca93152a12942508ef2952b41f42558ef4804f009c9ff84a109563792549cef7211a129c83f4a91ab4a0732546d4a327612a2677c803d01f23e42543d57907f50f561bd83d48903120464a4a7f90d22c2a00ec01d2d7d214600e885094fb007497a4a79803a469a539c01d1d9d29b600e961694cb007484d4a61803a509a426c01d1099294e00e9216949b00749ab492f803a24ba51bc01d1d3928c600e9544945700748d04161803a0582510c01d25cd287600e9292801f00740074257803a095a196c01d065914be00e852e942f0074a974a11803a565a477c01d11dd282e00e8f3c940b00749ec4943803a250a500c01d2b9527ee00e94d08907007424149f1803a574a4f5c01d22a9279600e916a93bf007481349c9803a52124e1c01d28e126ee00e8eee935b0074ad649a1803a49e24cfc01d2b0d265e00e90908a4b00742924995803a531a4c8c01d1ec5263e00e8a2a911f0074447498b803a4da24c2c01d268925e600e912a92e7007491541f3803a07ca4b6c01d249525a600e911092c70074939495f803a49824adc01d249903d600e80f48073007401c454b803a152a4a9c01d218521a609e8139165d21261ee8b5090271c3ca22476786f602fc93481cd08fe52da3a6c65d2b751b0e1bc86152735192e65e8c350a771bfcb1e451391ea1cec33544818d7a324a1eac70f017e0ada1e6c17d015206b21c9c6ff20a10d1e13b94a509090c8600e837503224ec424d94ca863b0dd453c944084d309a41b194be85fb143493b42698e16125419886f70cba490a11ad30f0fb61d44303849506620d1c2fe423386ea4cb2115c01d07f652fc0cb83cc840703b43ab4159860e05220abcf0501db007442440e9a03a242206dc6072011035ea7a92f280eb0fb42b840739d6e07040a4814d024e21a2038c047050e081405591ef04d100a632e870d0df6291ca2840279d02378200ec0750052080ca5786ab003a27ecaeb8a86803b03a406d80d7003a00a40138a7f029e01d42ef834b0b9a3ffc03980712a9a4f0c50e8af10276088c6f88f0702e23c9a074c0db005201d42e693530c3252bc35585df069619cc3b792dd27a1036e06b801d0052009c53f814f00ea173474793c681af00a403a85cd26a61864a5786ab0bbe0d2c4b4895f2a9a1dc44c592dd130901d601483d50c32277c0148fff00ea01c411580d7014e0eb455c40d781ae00a47ff8027003a080c4fd8a87044629fc0a78a7d12d204ec78e40d780520f5430c95d880fb1ab49b840778f7e267a033c3b707c100a60148a9300ce00a403a8071069a3ffc36e8ede80cf080c014877f00ce294c4fd820300521b14543402b827647c2014c02900560d3403b80ed01d218b4190407781ae00a43048a6480cf01d403982ff070a0d22015c0290456035c3d487a30f5a1b0c07680e901b601d4039807100ce00ac013801d072628440a781ff036e396c30a8609093a0c7403b8a4d14422b1c5568adb027637dc7968f0f1e9e01f403d82350466055c0ac848080ef03b4015849d142201dc50289f114020bf4505407781da00ac24e807300e200740138a11029e204c2d380770a26430448e8925117623ac31a86190b4a14f4a4b9695152d144e03980711026169c5188a3702764bfc7a78f170bba18d21c9c0290456035c3618a1112b625cc4c785ab28d6254c30a860912da25e418e895f2182247445d84c307ba261218ec0ed01d218b43a642fd8b56430448e8925117623ac26189950c75035e06b80292789089e1248d1481d7449c7df40d78052299401480d701d61b0c07680e9044e1864316819128de28c417e8a4c844f1b0c71583211462293451b87690c3614ea075c0d700521b0c0758227158e16b418e8e2b15b6258c99f431d8ee21b0c07680e90c3218b431a87bb0322238c1be90c714861edc3a98afc844f00a436180d701d62a242dc892511d6089c54686c2844f00a436180d701d616e4544892511d64cfc48e88bb00ee01cc7158ab3044e14f42ae813b141503ae3b8898f12e614ec30c861b1c5625e206bc0290d86035c075897305fa186430d839312be25e42a6851285fb1da429d40eb81ae00a436185b91fca2494475863505fa0e4c0758a3085fb00a436180d700ee) (ReplayFast.packedGroup 6 0x593496453818e164a2c9c086f2a17342e49d451018a521c2c88050878e021bfc67346c98d92421a3ccc7bd0f310b2e38082caa23b1d7488e535b96fa51245ba49078ede241a891c6632152448c38e52ab89264a2a943c499250d44e638187010dfe2fe2853c59f08b216927d0d2ab0b412d760408b5c8bc3186c2f04f6f8e164e640764e97894e48f2741c4ff0a6939ce3bd9139231d10e62ee8e96886b4f0c21a8445087210fc741463d9f4218f48538e729ecf197474e4f5f9d363a247528e2d062e3a5a74ecfe71d3a00e20a1c11b02863fba765cecb1ebe10947b347cf8f9e38027aecf6f26b63d729e3c24f1e114f166f882491be54f0e21a93c3087610cc74d53c39d12110485253b1aabe301c2d88b28a75700d41fe4ff589fa14e221acff5275610d421b8ea0a7573a6421e90b6a75332e428d8cc6a73b184c30a83f69c3f2d4428d8b549b87387c18c8e4e925324a46e153938a3a14645af508ba726390a843c6bf16f93a4e03183fa9cdf42142404e518c22138233cc60b148119de81981711f0d19d633a86770cf2422a33ad02d0cea40e2723ce931c8e19d47284dc3a10e370c7375393a05a10ac818415b82b61bd29c0c2dd04fd42a637a86f7014203b27fad0a92146110c7424fd99fb24f3c71e824f1fe93f6681293ed1fb13e4e03083fc9f1b3e341278f929f1b3ce40b68f8c9ef343d47bc4e938cee3a4a910cfcf1dc20a1c80d508981be03bc0ff5083a44207fa353c03f007a001a33dc6a70cf539ce31e94189ccf4fc47394ab19562420c22184351ccd420e73984372105421684290889eb73d6c9c093eb1cd924a64948e6d084e39a2494c42f125142267399093085642229c5c70f09a14e069f1841f1ccd4dc68639538a15744b4a044ab1a12639b421e907e8a271bfc3af82212156144c558481d8a3a020409c863b103a05da334c75f122e23dc1ed86690e764e2a5f6cbed25e5175e30585d7295e1514a9e87772952113c8c7536d8d5a196ca3152e5a5ca28dc50853698e0a4b629abc37f26194d4e9dd934d898604d43b35345813e026c15b53378202020a999cb770a362d8a996c46b0db93e5609d8f9494ff147466f486990d229fc5c649e581e62792574c0f915d13d3e3a78f4ea28303f49a6506381f2418a1e7c505079d39d68a08e74a343159c8d0532b8dfe5432119c60904650d1e1b983468923181c248531f8a92540297fc1c50ad6053297ac36329853ace75986f48fe30d2c3f848ef8c2223ba724c0351c9129363bb936c86bb0d7452649e581ce27924a0c6c112812ba60248ae8a5cf07549d54a538a9a294a34cc76d0d313e6e1738f9a900705cc40143cf879e5bba108c1d504214b76386967a97e71d84a434bef97de2fca4fdd4c913f54b1e5a28137173d2fbeac68bef0b6a300295fc06107fd4a4e1ed83d916b54a263bd84130a8a171caac4a31a72628c290bc035082e485a93fc4130ef615148c793268ecf0f4c3b34b3f8b962cfa93cc0a3096d2d0e15292c6967f1534311947a8c03153430043e5968616ac2dc8b3e8037006c44483e4a3e31f048f8460188261dec30092af0b4949ce3059242a4c31db43b58c8e9dd3065493085fd0eaa3ba2930c1950bfd38163a48e04a49b167c22685a496872d0c2d98c7ca1935ad4864524b8c26490e3bd84130b8e15148c7953ca45700d490bc54f2ab1480639d866e9cb70dc472d51f18c462702877d0ef056147be09e93b493af1e044eb4ebf9d7e4cf2787cf0b15023c3a745c70f24fd39fe51e903e9ceb189c4e04ad58eca2b52353ce750d4e39fc21a8e8aa10b564c7368431210947962a286050bf217fc7ff862b1f9928c62a68a30832729cc0c992bea34f16ec2d78b6aa2ff1e047e95111a70e45fa05bc0b709bd1f0e2a891108c1f183c3e087c2a343049cabe517f84820b4c158516d81be03cc29b439f872a0e7a8b5c1150a6d45568888148a28315142e28b82a27f261c2e386050b3e07bca89512b81be030a888c77f2b6d43bea3482b4a1b704f470d50c996ea16ac5b550c387d6267a860d383056142ee38288eca137180c3d9509197b2300ca368c0ea11b15142d249598b8e15144c3953d21de244a0c5c54d03151aee35d89588433086437b4ebf8a8e181475f507d8a9a18acabd5055a34a5b8a80ec5452039409e2e39288a03b171c2ba4fff8eca151c3ab4f9187e63e4423e4fe5ac2a00e27f0c0530aed3e5e3b2854b14213e4602985749ec717e43d48756956f2adc23b439180b20ae21c7c38f072203d27a7c755066e169279ec377056d3cae15896b305693c3ea668f0e9e371da430d91409e2f53342e28f0f87f6505a77cc1fd01e93bde28682d701e93bd617f8385283651ba779c16714f13bbe0a280389d9f0b0415f49d79fa6275a74ec54f14613a3e1cd8dfe93af475448e933713ad3a0605c83fa9cf70d3484a49d79fa6275a72dc9a113f5275e638848123aa247442d8c3b13ae52cc5f849d79876475448e885b18e2275c722cbad1a633f8c5ab49d795161c3413b956113ae332454287190e36268407a81892cfd275e48d90c724de18644eb81fb197f32fc660435586fe56fc30d817d06a931ce0f0917f03fd2bc62e294169383182c2a28f0b0b8a27022a1c6232b5500ae2d9802a890312042a18ccb18e632543ae86ff15e22ebc38f8cc30e6a))) (q (ReplayFast.packedGroup 6 0x1e3e070848f0f1e08623f8c2ff070a0dc43f8541b8b8e506c4a155d58c26051ca00960ea837051c1f9960e8ba7174c8b24493828e506a1e8c65d082e124c1f683d0aba30f6c62046b18d621d7437f95d0aba7059c536499f80ea267c1fa81470af1486e90d83fb0ae948ce32d92328cd31bfc33455d18a3a4d9a886c6632219572e11089f494771d7448b88f715ae28ec63453ff8e164c3c24a93fe94771d7451d54b18e0e52c2ae2c711256d4d067189340ab77597c03355b78222138aad6c54f0071430e1c289ca9287430c4a143e98e16124c1f496aea693185405d9348a21f38c403640b58e16443c379928b016a21429ffd3ff0de5564e24980389dd30dd4774875105f956361bc83b32d1d541624983e90cc6541251dc91514764472abac4fd281155169bd8a64952f2a5c49c54c188ca11ac76c4e4b9c964d0413e8038a8bb38c43ed4ee9892a51023edc70b26821bcc13d945c85fb185424a8eb10fb6064477482fca90f1b74a0cc34d1b614dee01b937aa72b55844d048118f0220424e4c6130a8a4d2c2e3961507d6064e0c989c8a5bf4abc0b5830714853afe24a8ebea4d705f49ca4525a4d6556a115d31f0a8e4b6c3c5822a817b02f41fe419384fa27ea05bc65d0e16181c11a8a2d092a1244aea8015066209d401c81931c62149405b499b8e1e18344cd8a410e921d1496f50bf86ee1f0486b90be945b02f41f88a0e93ab588451689d4846b125424283470ea208d296fc27712965adc96f89a0a6d3151c758930f0e22561297ac71104c64d027dec57700be3ef296ece312ab54aae2e286230f49157e1ee855e95a702bc95c8ad29423197450852938e2614aa935d5432c6147b662f8b75178e3f8c6454ead8dfe3ab289fcfad257a11d278dcb6116d60f5c5ab4849a5262122787c5c51e1d3ab63808c468a571acc29541938042064a3e1c0350f850f3e3a883ce8a93198c95540758a9201d2732c545227d325e38094c082674c7c099435f86be4bd203ec6ff00f925660ea95d08fab108c3ea48ef86ea23ba134d02712b1064e071819280e70164039402980524ada11ac26904692c2637f9642954f068c5844a71834629c21aec09d06b91e96302957526791e0e581870715351b1638689bf1fee27c22dcc5af0f050e4e365876907263cbc2dc86c525ba39948ea891d10b655147468c9b19be473409a870d255a1e9430987692a7a49ac65b91ed19b51b1696e8e650ed2551455386ff26d2325c75686c4954f3cbc3868e650b72475448d90c70ed250647468aa719a616ac96c926b19b658843908f1aa833335c4fc52dd8b723cbc6ffc70d1bfe3a7c9b7809b01722a5c4d096b70ea603b40c693149ccb07ec2dc4c99a9c2334a362c6c5193116e6aa2958d25ba39943b492d919ae0b2c2dc87012bee57145d952dd9cca564a5dec27725ba521ca0c8021004a4b6cacb8753177a4c52ac9d58d0ed24144aa28f2f0f02564c6ff966525ba521ca0c8e9f069a008c012805125b6410cacb8edf0cba1b52acbc4852d6e1272ac9ccd70e022ecca368cd2ab1b551479795930cf25632ac9cf2f0cf2475449187d72a8a3cbc3c095930dfe0ddc6ff82772cca4b7474f834d0046014482185330daa3b7aac9ce8d1766334c5b085b30f055636aeb91d5123a216c96c87011766326cae68cd2992f1b1464b46798eca19e2aa2c78115fe3994aa24a9784ee0d1cb3f95df0a0e2a5aac3c37d0e22577aaa2c6cb2a89557e386926aaa8b3a3462346798e1a19e2797c6cb1e5d5266a4c91d4aa730de41a683b4aa632a6c5819499a9322472a97cd711b16092c695552986f2438aa88cf050a8e2842a86c77f02ce1544a89550182ce0d128f9c0fd23e553d64d89511145b1c4451654d194e22c3aa5ac7512969532e3098021028e2a4274ece9d00721d5420b85a4a2ab151498e961515024552a63c51d1e3549ae0c5936f0c120dec9438a5313e209cc1584783827a28d49358782a98704f4a988a28a96f2cd4596871f160950163809404a94b043c15c42998532217aa51c519299e30e2a43d2dd00ba3a7aa42c77b14091e3e280878e84f309e472d54718f82426a797c7692272414278fc6030bf537e67978df904963c7a43ec1d910f9409612990249d6709d4759546b8a4a138a9f6c70327b24fb437f85ab1805518e344906c9e6b494489e82b49cfb29bc79a86f69b87370c73e545d891e03d25decbbd0335514e3608c1499c71b0467b4b4380b62d0a66bc70119bd2d966718cd70b5a2d92a26c7510de5512691a96e49f0b3e140b88e3e81af035cb4a542d8a523b12a15ccf307ba338a334c6bf0cd14fb637f93ec9fe354a448a4a7f8a3229fa67cc75d1fe119be4998917118223dc337873b0cb6157c67c54278ea2198c1fd8576a84b33dc2d68d04a8370fcc96d5419a5ba016474f541788fa104429b4e1fa726387a757c0ed1d5e00e29ffc50d23894fc637f870317d14fb63818c0ea7d71974a6f535b8a9a59ca559cab30b764d6a9f1c3dd284a0a8a9e8c56d27a143f653790fd0de54f6638186ff182921265a9884916ad4f46afc8f928dbf199436f53cf8cb244729e1c7030dfe2c92854d45309c11b7e07686df013e42a29d4c41523892dfe3898b7ea73306443048553093617fa757ceaf25551bb606f80e10e391b7e07686ed0dbe039489152c9ac9e) (q (ReplayFast.packedGroup 6 0xd9c1d890c28bef0a443658371153e09f417f819506ce09ecb45966528de362c0ee82492a5e51246d045ed83ee24ba148c1952cca1fc414895fd0daa152e1148d4b1ae10a461b88a9f04fa0bfc0ca836704c65994a3783850fe21dfc1a482912826152c38586e72bfa29443ed454b86e22a7c13e82ff032a0d9ca5e80db1f710a461b88a9f04fa0bfc0ca8367297a036c52586e71f71065606d8a9f04f60bfcb45966528de1fc42fb81950f4e1d9495b81dd04521c6471881f70bd90656b32865d052217dc0ca80db06e208a41c9801520121c643be82ff0eae51bc54f83b121863bd486881f715ed0a463f881950bee19743be80db153e09f413182ff2d165994a37866f0f421e7c3e0875714aa04d48d08bd503721384b2c854b05222bfc3c193fc8a97051c2a54bd594a2053252ad46f05fe19743be866f0f3e1d5c2fb87a1256e1fc40ca9665070a2954a0985f306921a6c348940327b2245445e8a51045214f458b859d0b4e15746a58ce31e512956a3782ff0bee1e8495b968b0312237e0fb8e308cdf19743be80db153e1fc433786ab1fa6237c52a86e32b81237e3f896650bee19bc57f8783045251bc0ee819505fe5a2c3d392b71c623aec3b28d4103ee2c5a3c1c2232c0119be1c2946f03ba17dc0ca865d0efa2a7c13e82ff2d161fc4337941303363af446f8349004200d43ab8f970f4e2c5c95b86911a9d19be0fd946f03ba197417f968b0cde07dca2e466f8fe2065432e8a9f04c60bfcb328a51052117de0ca877d01b62a7c13d826305fe5a2cb32946f070a0dc43f886e90dde19bc3c187b303ba1d9407a8ebb125e08a48878de507261aac2fb87db83f60a423c1c47f032a19743be946f02f20bfcb3287f10f3e1f043ab853d0fb63d8c36591d5123a233c2f38783248e30223c1c5e725b25154381878317aa51945ff4f638cba515458b8ff71ec6179a7fbcc0d18ba2f145b98703026e4b8c0d44f6391ae20cc468914903522e64a3f8b868fb751bc17f865d0efa2a7cb45827b2cca19bc37786e9032a1fc40c487db01ea379452886ab04c608a43e083930523596499d8f6327f6352c1484f63acb24cec6a58291182a301c5fe945718190a4617582909a9757a4b00466f953e1ba40ca865d0efa036c17f966528de0374337879f0eae07dc46f466f81c2037454f86ef28de0e141b887f10f6607dc33781fd0c5919be06e8ebd0bee1b2c2fb876523aa54c46a545f78eca2c5c6a541958cba1df454f82ff2cca51bc1c287f12c823ffc0cb8195092a1bbc4a685f70eae08a41c98b17029a352a0cac54d28de06543be82ff0cba3ffcb2080db153e09ecb4596650fe217e43ab87a704524adc7fb8e310bdb05343d38113140225cc08684df07262c5c6a08d4704aa343206dd46f05fe5bc42f585ed0bde036c3be865d1ec5036e3d496652de25904302860306e21e8c06d87f10daa57f4114814d07262c5c794866f2c015bc6a3781b728de07743d482ff2d16066c46f8021006a28443bf8e10ac03580460a55e9844657a2b77c61314995bb62d6915a9bbb216c45d8ddca92f086c1c94ddd861a1cfca4b4ddb8eba1d8461d4c839bb237741248dda96931d3c3aa8f5b06521692353c6a701050f965a483e5190616b464649ad935a05aa8f1c20d23c55bae3ab9119025e2872b74c10728d15b9e037809909de46a2aedc77f2bb55b963f691a5042619cc36a4dd78f42375a898c5a10b3a153489856e18b9e023400280dd004205aab6fcc03043e3142951c76525f22842713ce710bba389a31ec435254618f27f8c6ff1fe14bd6a8192f50521508e98a8753090925de35f83d9136225dc33853fd8ec2508a663c37727420ae2363c5450ae20f4c9fb924f1a0a331c36381350dfe318c11193fcadbb1acc32d8682adb7104c3bd918eadab2cf463185ad18a92d261f28b48ada3472c97656bf923a246c46790c713a959f607d967caabb139c25089349dcb202c44584f51dca25227acc4bb2ab913760b984dd02e23c2215bc273056d3c467ac8e139e2205cc0b78e12a15b550c85682aea75700849d554a5a4a2529404656b3ab3a47123ccc54b0ae91de63bc87989cd301a40378e68ad5f140438e52558a1a4952b44d02d09ea40d2b3dc6cb2199597e3898b6c9fc3022487d8fe0ac9f153cab985a50a0a18b22eac5d522c90d9e9c3959b06cd54063bf89972a0200e2b26caa109b5457630d915d2775592e3038812a2b74cfc8ad93ba94771dfc51d48fd8ede23f2a48ca7f0a3632da9e6c30327994e9e3818bda9f3f181c24a8f9ea1c314fca488e5521c20f4c9d353f38c364fca9c6c7030d721c4c9c655038e064e369c69502909b140c42656498c363302b21c75f0ec23142b1ec9bb09bd58ee36c80891dbd42ee3ae90baac2f452c0d755f387a6283aaf0cc07027a2e1aaecc7f90769575e76c82d907a611fc82b55cb844608845e755b58c32167293dc53d2ce548c6111822117a9460e3aa8301060658542b98943029142a685485309f9b1c44b1f4ecb8442088c58c4ce9970e04dc5944c1782fa3172415c70d182e460c10d82b90562028c13181af105648c260bc85910c246f44189231035e098c0518fb68cdf1d7437f866f182e1ab4ae59366868752fc987927b03d23f341a14a3b860656d23e7cecb0f9d19be37f875d147619bcb1d83dd19d1) (ReplayFast.packedGroup 6 0xd842c48f8705d257d47dd857b06c602ac8148ecf0fd10ba601e8069012646543f7925305d202aa1b1c113203e04347218133021e079c2bd81b1125605b479643618aca1bb48169035022a40c4318903303b216247c340d3822604340838ee10aca40d437080d306c20d8c8168201840240ba370c0f7022a40c42b2903509d6041c770810d1c86044c80f8621007a236c3f582eb0155190e2559535225d17c681985f10ced15ee09987530e9e1d5406f8d7b05020a143704565822a40c42b2902b0af6043472196530fbe222c405887f2a1240b42ca8f870c8641ac8148fbb2caa3cb4375cebb0bb617d474a902e8af704342b2902b022a40c472186eb205a542444687eb01c2037406f89731dc212ac2bd46eb8b02165433b46e1a01e406a321c133021e038406e80df12e63b84a7b87df1016190c7c3906b1f7607dc0f3464382660cd4095928e8acb038406f80d9021a262c2b245f182e64abc79682ff20b115960998e59041a4bb21e2c84b206504ce099826d820e3b82099c10d1c8604cc8198565022a40c41e2902b04da19dc3298ff684db0f14815826d01b203842b280df1316407c0868e43021e045481894f723fa1f7c142887f20361ca481c86ef2a2a40ba1e2c26d01b203842b280df1316407c0868e43021e0f148fe8281051a0a147e7901b00c648122c7c4e7205d0f1606c80e10aca037c4c5810d1c8604cc8198d7b0cee05cc79681210b2e163c1e2857d94ca3962136c0d901c2159406f898b203e04548188d4f093e159408a9031094a40bc255902b07861e0c7dd95ef0be2130406c80e101be262c80f810d1c8604cc0878d7b0dde1bac370901b057a0a142be826d108e1f8c9bb94f71cb219dc88b80dd01b2018409089ac8afb35ec1a88399205104ce08681071dc215f48168565021e038406e80df01b235ec72186431316407c5678f971cb243bc8158133205e18b42ed923ca1df0454818857b07fb0ff43f6457b81b2038406f898b203e0bac48743fda34a5422099c3c308ca190c031949323320ff41fd8e530b0a15ec0994acf81b203842b280df020e262c80f8e431dc20454818849f094a12ac817902b07864ddc5678e589617222ca84457d8b02159608a903101c235ec81a85650c6240cc089901f0dda40b47cb84590b0e15f45854f97822a40c4749c72b206d1bb608a9031206a146c3764acf88ca3a4a376c6ed205e037406f80e1022a40c44b98ee10226407c567828520361bbc6a74acf81ba037c0708115206225cc770810d1c86044c80f8631206613ac087890f0fda46949bb9509081640ac33984650dad1bb608a90310226407c06e80df01c225cc770810d1c86043c17596872b4d159608a9031206a043c376902d020e3b8408681131c86407c01e8201205e0d8c17491f2840304347218113203e43bc08a903109d6043c07b82010a4622cc3f58f97121d0806089901f021a024c0378115206213ac08780f701c2037406c8d7b093e12ac37786eb2056406c1e18ed1057a08048d8921524062b3c72c81d51f0e018c7dd81291359080614282bd00de09ac96a820100323f3c50e85652cfa07540ec8fbb02523e1a861d1a52d8d1bb6376910e9e53043472148378b1240ca376c11520621ca43959039206e1a3c3764361822a40c481a84eb021e03dc04983611f0e01ac0ec90c286c3024c08a9031206a13ac07b80e101be036408688371c86407c0348363205e0f2494c8361057e3eec81481291c8600f480f810f022a40c407b80d926ee39649b094f70fc21fac794872925054d860948d7b255e1dfc2c485912066299494dc1731e594a660878115206203dc45885230e524ddc941c4ab2072058c81543639c8600f4034901f0126045481884eb021e03dc06f84a523e6148c14082851162396480d8361057e4d847dd83632051430e44d87fb1162176c291849f094a430a923d01f1a9f1ca481c410f822a40c46a790370886390c08791698e56407a861c5a3205d353e861811501c243bc347810d1a9d43be877910f8226407a877d039022a1ca481850d18e52407a861c41d022a40c4845902d083e56f48154fff85020a14902901a9fef16548164fb9a3fa3e5e14286ef20353d8e7298fba9e5302bc056828503464dcc80d4ef5a06a3af62c28f869a9f390c818908b086e4a6c8154afd8eba45a2510cd4f0f65257e175822115f91bde05f8a0f0aaa12543878eb11d0e1bdc3a887530e8a1d2c13994bf12be28840964de5925e25b416c4d07839a098ca1d4ba994e6563c01c4555831e1554a5f486990d22d4c5d48137186931a64cb8e1892bf185416c895f0bf13026683853b18d115263d0936e86bb0ddc4a582772bbe0d1c2a4836b0a0e43dc1ae4bff86ee1c3413b95df068e141c37690f721dd056e386894b04ee1d4c0ad4bd58ee20dfc8db4b81826e585c7f142998e060baca59821f053129562a295d317011a669598bbb18fe1a646284a4b8b3616742a88f8a8fb71a44170937e8f0717d4a23477d8772129c761953301591dae34e8b388dcf1ab462f45638eba590a1fec56307f919be3b594eb28bd17de011929886cf025c94142918bba4b9a0cad5e117b5036e14886cb06e2065406d96650fe21b54114839306ce35c480383b120110d9e3bf80db0522599411483930fe2065436a85f706e2402454f827d05fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c19d902f0423129487c41538e4a40e206ec26d205600347c3884b1c8605b4796856d00c203740fd815281bb0a7c1d9800d1f0e35ec069826d2056212c721816d1e5a0e8481481d700d63b8407e81ff034606c49628fbb023e037481a84eb0422228481786e92035037607e809301a6160481684e91142406c1688851125e40e481782cf235e4d3a006c1df04da40ac069800d02d645840108f2d01ba162481981730757390c1b0c4510111037677081df001a45847968045255e3eec0d2829f02d600b413f802101fa143c069902d00de037481793db083a022484540dd83be45847968045255e3eec0d2816b023200d40108033074240a40e988a120360b4453080dc801b0a7c1d083ab206e0604770826d20560a7c006836103463cb40228a3b03be4874180848907821624634903300ae05cc7214489a06e40b421493db205e26ec50e80571dbd0f8e16b850724b50eae770826d20560a7c006836103463cb402280fd0126143c06990fb1c8601a40b990330b1215fc2c2902d211640d4b4493db205e02841e183ab074240a463481db058e018c44d922109110eae0d18ee11e5a01143bf8d7b05a24e0c1d090291396076c06e43619e5a28ec18981df1af61fe42ef8f0b074252f458b9029243a3ec41808fbb034a482c80d8eed2b520e4c3868fc2801b28ec14f826d20563b84069806106c243ec1b78317013a027c0508fbb203640bc8d18e43007a03f4287934f001a1fb481c91a502c640b48458aea86df390c01e80610a1e0f0c1e0902f205a422cb36913a86c309b4815806114760a7c770903703021b2c18b803707860f04817902d054e44ecabe84a508521e6c4a183ed19710c5e03083a118d10a7e136902b1dc2034c80f848b1c8600f414f81a3062e40cc22081731e5a0d941b08e9286cb39241e0902f27b640b21b0c29f01a609b4815848b1c860c5c81981731e5a19dc8ec877f024211040d18ee1007a0d84227902d27b640bc8d08363814235ec2be43619af63e4c2b38e5906a34e94aa2431781a609b4815848b1cb20a7c069826d2056122c721901f062e40bc1e1937700c6119411483fb252a273a18bc29f03463b84069826d2056122c721901f01fa4d3c3f68729260a469481c846502c61b5c816867324590a7e069826d2056122c721901f0a1e1ca43959039206e058c845829f08ca0c5c7c3816d27a23cb218bc46501a6077c0ff82a71e5a171443442a782425b1214fc0d30916390c819867702e65864796426d81a609b420e8437011a390a136cee109560f4c287826d054e0a7c1d08350853f09fc7218069095603f40498d7b074240a41b082811f321fcc3f588b7126a18bc1d983ab062e1fe40e781df24063e1c33b82c702da0a7c79692ff0f650c5e17783ab07660a047cc87e9205209fc6bd81f113e20d8c16382cf053e40e43d992c513be141c0db8f2d206a40bc18b8fba86c740a407e809301a6226c15f81d703a640d47c38fbb0a0a04a495789c3243a0bfcad24361874240a413f8e4300d203f404980d306c2068c89787e910fe0bcc91182bb05a2226c15f81d703a640d4a8a8f871f7640bc094836f255d0d861d0902904fe390c03484ab01fa024c0698361116622c444e82f30576226c15f81d703a640d4a8a8f871f762b9c8174361926a18bc8414351a052027404f80a12d023eec80d84db06a22962153c26d1c863b8480f8361110a09b4721901f1dc20d849bb91a5095601241e9850f054e027c050901b205e136c14283b914f654248f983e1205a16b422c903286c312ac3f6889f121e1ca4142903920361bbc41a902e854f407c72183d3234a4ddc72c82a71e5a017c1b09509205a0d8c2c885891f4d0d8e6bd86770e5240e49a8854f0b0e55121b0cf2d006a048433b872920724d44a84902c854f05cc0b690331f0e54242c4902c84db3b84136801f00aa014c7e78f2d054e40dc333813320d212ac024827f06c20d8c816888508b60f9c2ac903286c712ac07e87ed116a44bc29181a3034a18bc4148fba86c312ac02483b707c60ba65858880854f034c046847108ba40cc329902c84ff13b4275903913be40d2136c0d3220d006e89e93751f9e406c0278667040a006a100c4ab1ff1022e06990fb20561624238808b054e40b45508fcf203e3b84146863883cf4944770413381a60232087d1a520c90376049827f0dde0a0481c80ab059e46ba069c565206a04cc07080dd01be25cc0898ee1203e079c796810f1046034c14082850af6406c7dd81d5042e09fc0d2811d21fd034e08787ed01ba037c07089731dc20434721803d01a6045481880f71f32569c057902b205e127c768410f83ce3cb406e80df01c225cc770810d1c86159481a810f234a1f8ca7b816d02e63e1c8198589205a1bb4575820083cf04cc0f3826d041a08b2136c10d022639620f3c113021a0ba2069c5db01a6079c7dd81071dc20694796810d022609b4174c05f1cb109b609985db01a6079c7dd81071dc2069479681250aca2a8c8d941e784da443c09980d3034604bc06e819906ca406c0f39029058e159481a81db05ce0a1479481152062159481a84eb02661d4c3a7875501ee35ec03c8069007a570c4358e59205e12acb75902a81a704548188565206a13ac07b81071dc2024c08681131c86407c034803d01a618c43769033205a) (ReplayFast.packedGroup 6 0x40c404d8e43017640cc33b81731e5a47643bf80710036459449b854513ca502200dc00d206202ec04d8e430cee40cc0b98f2d23b21dfc03881df024229dc0e18d7b21ea09a40d181cf209e191c81a86551f76006c770803d01f250e4abe902b0efa40bc7ac8ec484d3193c32a864715e2151426689e52471073e0d894bd033101c604d8e43017619dc81981731e5a476409081df001a40c406982690a4e073c038809d03620e3c0cc407180e2407c04d8e43017619dc0ef800d206209a429380d3039e261480d82bd0c8e40d4317903302e63cb400d8ee101f201a47dd904f12b240bc724942c839f003481882690c8e40d4294862f00e2407c04d8e43017619dc81981731e5a476409081df00363b8407c806920524874ac095830582073a134c00d2062026c72180bb0cee40cc0b98f2d00e247643bf812104d256044f2916b249e4b0472c42698136390c05d903302e63cb4069867703be07fc0d88fbb038a068c8ec812100363b8401e80f9001a40c41c58a2b24ea40bc876903504d21df4136d57d205501c604d8e43017619dc0ef800d2062034c03885290a4e223c1d0800d2062191c81a862f0136390c05d8677206605cc79691d90242077c00d8ee101f201a4814921d2b02560c16381cf8be23c7c2d18fbb12b240ba038c09b1c8602ec33b903302e63cb48ec877f0242077c00d8ee101f2003481880d303fe0e840d181b1205256047dd89e5111e45ac80d924f00e24b047e740bb80363b8404d8e4301f201a4049800d2062034c32880bb03fe14440e781e1205209b420e846b08a6117c81b902d2d1240ac1db8405234a46a416082c7203e1034126426d81a60034818865101765a840ff40bb801a40c4328801b1dc2026c721803d01f2034c0d180bb0a7214c427284fd09f6127c816902f015a0eec06ec7e910fe121a05dc00d2062117c8158453205a0edc23590370302107400d8ee10136390c07c809301a64ddc80f824d074202ec20681f120523eec163800f036240e479687d502da076c77a40bb830240b400d8ee10136390c07c8093001a40c41d081f12052003c0e990390cea0b3c7d4409b801a40c443c800d2062026c3239035206643ac815813308de115c81b902d1eaa223444191dd23d23cb42168fce8137026c8ee8f2c813740cc006903121d640ac069813502de3e1c0ef910b2d86026c3d18615017640bc8b68a2a817740cc00d8ee1094e33449c78b648137003481890eb026a40cc0b78f8722165b0c06981df142a40ac00d8ee1039a04a495794bd22ca2a4449b85db0a9a107422b89dd205a394c74b902e8037003481880dd03823cb400d849f017612fc267902f20560ee404d8e431542444c20e8457206640b42778ac327be220204dc00d2062006c25f902f09a6127c06e81b31f760704796811d0392068c6bd816d02e63e1c81984d70b0a0e6495290352052407c27885dd058203fc3e3401b84da0034818853101ba0704796801b1c8605b47c38173206600348188585206a077c04d82a9001e0e842bdd03906771ed481442a9801a40c406e81c11e5a006c7218173206611ac982401b84da03740d98fbb012a0704796811d001a40c40698aa100a243ac20e846d08de115c8159033206e40b42ac806f076e006c80f85370a021c9c81c426d81ba0704796800d20621944819817304d90376006903101a6494472180dd03fe1944819867702e6122479640dda4a2390c034800d2062522481581cf03ba078c0f081df1f7640d48148f87012a05b479683831d6e407c24f84bf01fe0b0481783b909e24904761400d801a0374136d2511c85037606e826d001a034c15481ff0c9a18348198eb525350aa606e800d03c2077c7c3816d24da0e0c796410f8b8a053206ec33b0c5e09b406e902d09d2003428780d31af607d42b28e43211604041548401291a127c02e85232056043c45a42a99af6034c006826d067607d42b287c1055613441548e588acb3eb49c582308677003492880dd205a034c13681ff03be3e1c0ee8fbb012a078481481cf225a4224274806f001a143c721908b020205b47968383203e1ca4160903923521c748d2970484db037481684e900de00342878d7b034607040d981c91e5a3eec08e826d1c86422c080816d02e63e1c81981df09ae0cec81583b70b0a40d42b29029080a025444691a5104246a4b878185057640e42ee89730a0e40ba2b2c1c907420e942c5857f1cb2016c155904489af07542c290348677390c0808d7b06760e6495290291142406c9038e5886770174069893d09ae4b3472c426da4a2003206ec00d24a200342878d7b1c8603741368f2d0382016419d84890cee0574537877b0cba57aa244c05924190cee006826d1e5a460402c81c11d6e390c06e80d30676077c88190bf03fd0cee006826d1e5a0704721867708b240dc8b491eb1dbd05768c0805903823adc940815c84db09b472140dd801a034c6bd80dd1e5a09b60b68173106e3e1a06eceb70382460426a84d709a2077cb548676801b037419d800d1f0e09b48158e430cee05b4796856d03e2053219dc26d20560a7e069848a81bb00347c3829f04da40ac77080d301ba40cc33b816f1c863cb487d91b9206e1074228833b074240a219dd02d030209fc03580fd0126075c19d903513be40e433a90c32e1d0cee81680fd0c62)) (q (ReplayFast.packedGroup 6 0xd8e0758067083a0034a6b84531c8640b400d8aeb1dc222449828edf224e0d8c8f5429f9f0e40bc0758067083a003414f8457205a2bac448912720d63eec0d8800d00ce10740758457205a2bac448912720d63eec0019296853f3e1c8178067083a000c0068e43085a11cc3ef880b20d60a7a239ce43001a53dc9828edf23d63b82216c157205600340d18ae904db0704770415781d6019c20e800d08be118c2258e43205a09b47c38157205e006c5758ee1112252248938363837209a20abce43205a40cc0ab82c684f3006c770426d800609b20e1c50d01e903ae0e1902b2062019c001826d1f0e03ac27484e7205a40bc22780a1206e09fc8b4426d80c204840a740eb838640ac030800304da40b407581d11f7606c494b426d84da40d40f181c3205601848188067001a034c1e0844f08a2142481b8e430302040407a82bb231a3eec091905904f200e2075c0eb206640c4033841d001a000415487df23ba4cdc72142a99116202c2028017237d09b600182a91f0e04840e1826c855340c427580eb206618c40e1902b00ce0aa4721847306c50aa607581550c32070c81582a900cd0d8e20e800d06c610b4816847d889e40da239c1d9001a202c46c906b0c423eec2ed8eba885b18c446286cb0b810d8e08081d900023b9483042a988a216720e1c0d306c610b481a80eb206640c40e18f870c620f4c033841d0006003483582a9102a449c81688cb0fca1704b298e4308ba40dca9b86ba8387034c0ef808503fe070c721442da3ba10b221fd2b920d510b6069806701d60f4c2168f872062003472196530fbe202c43f86eb04d110b6042960a85535a64a8442a7a3ce3b7a075d03100ce1074001800d01a60aa4815806108ce1134721902d054e14440a59103206a04647c380eb12910a9e8188e43020240b400681a3038206c47708fbb007a53dc3ef87e1103e1fac056934f093e40bcb6282a702323e1c0e88ee5030a57c481a42a985520d968ee8e428553000c0a681c3801a068c0e0836480cf0034069806720560aa4ae78e43038640c4b2987df1116202ca84902d0b123e1c83583639f7606c43e941c386c6019c81580d32b9e390c0218ff5205a070c3ef888b20ca3d5cb4441c3801a070a1b1c0d32b9e0d8a1c1c00302990d968738ee086c70aa4033902b01a60e0c4a88ff520610c5e36e8fd3206d0aa60018fd7126e40ca05dce1f2061019e05d8066853f4a5c7dd4157801a133c25c8ee100e240ba05dc0032755019eabe8003801a02ec81880672066055c1548b55000640b41b183c10ace02ec81883171c86019c8198157053e3e1c154800d01a635ec31890350a12078cacc808706ca3eec83591270fca53dc77081c103fd0d96030809d0362048c4c8898c86c70c5c72180bb2062019c14f8f87001a40ac54796530fbe202c239431782ae034cae742a981a610cc220902b1c860184044429f82ae019c81980bb2062034c14f8433087e110481590371c86159c2b78fe0853f019c81980bb2062055c001902d0b2a40d4318829e8007055c0339033017640c42ab800d01a6109c2a2800302420aa431890352372078c24491d90b2e390c770896b03fe10b401e8071034640ac1b2902f062e0d8a001c003017640c40ab8f8708fa46e4721447d801a3efc8938473a0d63aec7dd400380ce40cc05d9031084e13a42018157001a034c78284731f0e1674315862901ea0aec8dc8e430202000c8c681d71f7640a40d88387131911ce0338a8f00c23c140ab9033017640c406982a90c6240d48dc81e3091247643148ee106de03d41c58c688553019c81980bb2062109c0ab829f801a2d520abc29f083a019c81980bb2062155c00680d31af6493c154902d08fa051c0a2934b21f60fac7218fbf224e23242de8631206a3adc0f181b11dc23eec038906b205e3e1c050847302ae26b223ec0bb00ce0a7c154902d249e107481990310aae00340698eb51dc210b481584691c863efc46485bd0c6240d40f181fe885b542402484ab2b750aa6927841d2062155c00680d308ba113c721902b151e4d2c02196530b463ad43f0902f1526220c154429f80ce02ec14f94e50f3657f481b429f80ce02ec927829f085911ce24e944701e229b48b0859c885b40cc818800d205611f454784730b4640bc2508b5f0c6240d40f1934b2b65019e2e38066839f39dc7214067817640c403385c9039d019e05d90310ada40ac1c18557001a034c5aa95cf1c86010cb2987df0fc2202c441806707c240b400b85810b1240d430e91bf1f0d0e0e069841f086e40b411c8e42839f15b481585a7026a003425584a91dc22a847218437165e35345ac41cbaca612841dc93b70fc102ee05d8531039e0e0c817841d20560ee42ab800d130e072c7708049094e0f84440888911161f9c57594f7205a115c721438381760b1e06982c6839f02ec06981cf058f13ec29b41cf839e118c72180bb01a6458c816856d206640bc00680711d6e3b8215ec9a90b7d073e29880bb81a602ec0e7902d09fa4f0491242a987720f820e7c0bb244a02ec819800d099e12e4770902f21d6073a134d06b1f75073e0388e428177127c2ab800d29ae15b4721902b008602ec816895100ce22243f381c3a9ee020c77080ff0706407a05dc4532ae9026e8c68f8680e310bc00dc3bb09de4f84a7b400d801a) (q (ReplayFast.packedGroup 6 0x222c202801704da3e1c0f28585206a01bc04980a101a609e428380f504af095c15d82bf205109e6816800d00063cb402280fd01061f7c0378093207209e481482cf057d09e61d090d084db00347df91270142000c79680d32caa25248149035125e25a416a92468473034c04741d58a1e40b421383c52115049620e80d3047207540924239883a034c81a826d011e08e2136c41d0786140c069826d0b46176c2f78279037640c213cc0031e5a0034069850f09d609e47c3887d0a3e09a477081b3257909e620e80030b12034498e805707f109b620e850301a612e426290311dc203f427582691f0e023c06842698126000c796800d01a6046c0ec918b057629f211cce4303aa10740018f2d007e00347dd8239093e12e4262903101a23b8407e8f87034a10fc05642398b462a8c1fb41d5883a034c2c09033088240c487484b90bea413c847406780063cb40d2811d0fbe1f8440f87eb030a000c79681a501a607540e99035205214144c7897900cd08462ed90e882af13ec31780a100063cb406980450ca2077453e82bb02ae033c0ed81d920523e1c16d89790252406c80f8285042202ac0d18199071e3e2a108d01b2066000c3f687e9234a210c7aa902b078643a425c933d25aa4a347e74157a066024c27d80a102ae03ec80f800f12f215ea0e7c3c321d212e499e969082af13d403791a90ff646942ed8f5521d240aa0a5c0031e5a18bc0d281270ca240ca093c0031e5a047427a800d25ce176c874902b023f3d54a7e91c2821f3dac7c340eb8bba3b32042c49f094a0fe402e8ee080d70604069872b0e4a407c15990388093116c0464009aca6487caae4003801201240018af1029900260359031001240b4075903321d6390c217806b206243ac721804929123b84030800d29ee1f7c3f2880b119202142ab81510242048c1348f86810b03ac81980030c5e00342de406b801240b4075903300920034069842700d622d43f18085205e043c77094f7039d043e2628eb480d70024816806b021e03ac819842709d20184001862f023e390c0808523093e0ffa08fc0d31ced043e02495f8810b03ac81984272d0901ae81680eb2066109c2748049000618bc069806b078601d481792bd1dc203f4108406b8ace155c81680eb2066109c27480030c5e00342de88c5118e222c45a8aeb205e244c3118505288e3b5c24f8ee101fa148a004c06101a60eac00180092062112c2ef831680130024770806b00c2000c042849f094a40bc05085031376043c81c8725206e113c8e5410f81a6058c81b872b203e0b5c0fa80f4810b00340759033088253dc3f388b701f2000c317852309da139c81c902f01423ee413f901e801303ac8198049001a034c75a9489098a127c818902f09ce043c72181010882021445a88b30fc622740418009090d043e03080d306c101ae02480030c5e003406981190242048c7c38fbb00d602540e8810f1dc23ad4a449031023e46fc40a88b7010a04960478e42810b0124a44903101a63ad40759033000618bc08084410109047e262902f09ce1074228844f1c8640dc08080851162226c15d82a72acd043e0908f8702463eec1e0800d021e107422892091c85043e0908f8702463eec0e88127024a04640759033001a35ec8df91270fca46e472194f708821114818903709fa1a4a075c003021e0126024826c810b127c262858f0a45019e80d9063203d01268ee8e43007a012481580610346000c00681b11f76019c7c3812123b2413c042903106de034411d849f094a4b4481780a12bde29540a740d1a062390c22088372115021607c80690c5e0034323865121d240d4819902f00e225642ee902d057625f427e81f280cf00340e880670c8e40d4835880d104257d42ed85dd21d240ba033c11f03a200343e590311c8600f407c800d0fd21f7c9a780ad29ee40bc24f844107864b448194049809203e41b240498346000c31780d3009240cc03394d70472573c818902d083a13a432140678346003472190e70ca240c2024c1a301a6019c7c381b1010a169c0248003001a10ec11d90e715d2127c818902f09f6191c8ec877f1fb6413c2d1859a810b02147214067800601240d1800d01a222443f78067015a40b424f84a7205e168c2ed81b11f76074434340d1801a09e2033cf3b1eaa40c43239034800700340698067083a03ac0ab902b00060e0c0d1814b093e12fc77080490476390c22b8085205a3e1c06880ad0fda1fa48ce8ee520d63d8c81a40d180ce03ac006841d0706068c0a5849f000612fc77081572056012411d8e4308ae40b4a6b903301a602147c380d11f6a224413cc1b1224e09a211dd4f701f24a420a5c0eb058e000e07580670006034c11d8121010a09e4819846b053e12240a5429f82ae40ac069823b010a390c021902f00ce107400681a303823b84a7b80f9094e4a4213cc2791dc2000c11d829f04f209b214fc1212d5509e613c903701a6000c11d808502ae019c721902b205e0ee420e800d15d203e425381a30a2a199c7e7805f220509e6069823b010a390c81780eb00ce10740068455205a09e40e080590006440c11dd02f01d6019c20e800d01a63e1c14f846b08aa11bc819902d1c8610b400d8aeb1dc2224475a9127093e41ac91e8fbb0bb6077411d429f9f0e40bc1b19033053e014c244c05f1dbd) (ReplayFast.packedGroup 6 0x35ec25f8045206a019c2f7808703463eb48248e43011e03fc80f870d2549021e0ee80670bde000c99e8d7b01a600447708045206a12fc27d903308fe3cb40438fad01864124a4494691c86023c010902b072603fc0cc8559177e407c1b9870d28624df2043c01103663b82033c0111dc206cc5544045897e17d40f48783155200d40128663037a45e4062870d25d219148d64011a06602840018f2d001a011472180f9002240b421794f7010e3eec0d2880300ce002c108902a810f0114721800d20660044816842f29ee1f9446487e111061f7c445847f040240d40018f2d0bea021c874902b0ab20edc7da84090b7e3e7427b86af0cdd021e23f8045040240d42fa8e4320660044816842f0a0a03e4818800b03462b9c89282391f0d004623f8045040240d40f180d3125e1414721903301420f240438fbb0bea004400581a303360674010827b1cb5021e1e480f900063cb40d2880304da04948154045808a021c0e7c4570265021e02281430a06028c0018f2d1af640c400581a3034a3eec0ee82071f0e021c0e79035157a17d4880862c839f03f42758268810f0f242818087039e2534ad5819a839f29bc0508033004204bc7b3414381a65b02022d02d008a022681980031e5a0034069808900ae40ac993969e808b40b481980031e5a003420e822f0a1e073c237902b206e15640228f87028640d47aa88911192093636585be8287191c885879b2d862dbc9598b6a808b40b41db80031e5a15640378045012600340698d790236093481a81e304ae3ed420480d50cea3fbc0a187cd10a2203440a82fb2036220c46582051f3a178c2df42578ab201144468891110623241f085bd095a4562126d4db22523d52117d02d2066000c796800d2062002c07e81a3034a3eec1038f870472394c81a8631045d08e627480031e5a00340698d7b0c5e08bc81a85f5125e19244a6863f2c5a0aec01a8013288e075c804835b205108be08d84e903b23b94b5e88b1118a148c2e086b51d19081e0ee8ae7221604a4b0f93248403390c07c808e837712fcb33845508ae40dc72180ff203e2d0c126408fa06640bc0018f2d1c8600fc006808f2062110431880830fbe1f94464820103764c5c8154201911640bc2818507205a40e438996c6837740cc04790310c62390c22084eb001a000c796803f01061f9c45b8523093e3b442ed933d07ee055e7219033206211040018f2d001a00fc04187df1016536c7c381df11b2222c31884eb02ae40b423d86ab2d9e102c31083bf03b623f20abc06b08f9023e8198e4301a613ec0478537001a35ec24f84bf097612e425e8ee1205610ec9528399203e40a47dc814b8f6a40e2047d03300063cb4721800d011e14a425c96092056050621d80d18ab22d4a047ce4301a6023c10381bb260a3b7c2258b43205a3b840ab814b1f75023e317903300063cb401f800d205610ec2ac8cba802f4914041400b8016407c1008e43002e050403180031e5a023c08d8f87001a03447ff892a801708040018f2d011e046c7c380d10402390c00b814100c6000c796808f023a3eec04e811b1f0e002c08c903101fa011400680d3047653dc24f84a50fc640bc1e189bb0f06082c81a901b09d60f8c1d090392052076c1b34201802e050403191088283005cb6682a71c86000c796808f02363e1c00680d11255023e0018f2d008a00348188017040240cc04782570472390ca7b87e1230a05042ab892b050208ec24f822f054f0a0405180d31cb24d949104239802e034cb608238853f0f0c7b685a2847340c400b82012066023c12b80031e5a01140068239093e0a7c0a088011012207c46582a7206a18c42de42a78786000c79687832bde3eec2ed8ecd03a63d04814429f811e005c1e18239093e155cb484239a06240b42748017040240cc047825701fa000c796804501a602b43f687f3234a22dc2918631206a102c497823908d240dc395867505ae407a12bc427024a40b2047c2012066005c81880031e5a011400680d3205e129412b8e43053e1074047429f802e00340018f2d008a40c4819902f094a095c72180d327b65b048164257888208ea100d03101fa000c7968045001a08047218257205e12949a7823b0fda422c8ce82798b02043c81a425783aa005a100c84b002f40c4006902b21ce390c00b841f086640b412b9032802f40c4815800d21ce390c0018f2d002e40cc1008257205908061fe912e802f44bc3f6880501fa15648e18017040109b605080031e5a011400694f70476127c2d187830bb6019c7dd425781fa000c7968045001a116c2c08589206a3e1c087811b101a1fac8c2912f015a0504815849f0aae015c8ed41e58fda4674087c0031e5a00342c4810e817702ec26280d3257a000c77184c5078601741ff40bb898a01741e1800d25a20794b3380ba83cb017426283c30b8e0ffa0eac0a1001a034c04981d5083a1134233845f08ca40b47218e69206240dc08094f709d21f7c44584050816005c33a826d0a0e3e1c2c2903504ae496a0eac0031e5a00340ea81250b02162481a8f8703b23fbc89387e529ee212c72141d583aa40c427d84b9233507560ea82391c85075607e81d5205a000c7968045001a3efc04188070fc21fac0f28fbb034a397c0568557093e0fda0f2d02d03aa03f400680031e5a011404184e90fbe)))) (q (q (ReplayFast.packedGroup 6 0x34c6bd862f0012014477080fd094a597420e84290112022c81b40519f5a159426a93ca8013012c8188011205e40b42778e4321160022025c00100961944323864f206a0144008902f00063cb400692af263a41dc7dd85dd29a101460258647000619443bc864f1e5a507498e95830efe2c5c1be967b219e597a025c00103be034c0ff4009802240bc0018f2d001a00fc0808009010640ac3f388b70a46127c25292fb1dc100068168011205e0eec277800100a20044817902d1f0e00040438aeb083a0eec277807100063cb408d806f01320034069963520d659541898fbb2052495c7e7804b090e227c3e482052392406a043c011205e0eec27796a7111901c67c3902d002240bc0018f2d001a390c01f8071010e2baa038c0031e5a00047c3811b002240bc81683bb09de003420e908b1eae40d44a48051ad4e2032000c0031e5a3e1c008902f205a13bc006849f000240c4038902b094e3b840288e4312a2013483280879122225489387e72d923fba028c0031e5a046c008902f09de00340288fad12fe444c0d18fbb2066074421091c305522002038cf87000240c424f902d01a6021c77080711c86212c2318e830b3901c6008902f001a02b40389032810f3e1c0009031093e0044817902d09de000c796800d1af652240d98fbb03a2021c80f90eb1c8600fc07f808f206602b622f92a8811f10bc04182a90fbd021ea44805d15764a9a000c49f00063cb408d8011205e40b41dd806f0132003406984a509423b84815805d25f64e144bf81a31f76074404381010206390c80f884b053a0a94819901b1f9e000410287cc810f07440018f2d023640b4008902f010e20348ce88212dce061415d85dd206a078c4b9850d20720b0c164901f053a406a043c1d100063cb40068fee808b04747dd40198302034c3958725203e3bdc81c40118022034c0228ee1003213ec25f86510a6d006600c903080cf03bc8188e43020201a406980672052075c043827f111e5b8c80d4087a06e45a48184067a06e40c4171815280330064815800d010e1f7cb2980671c85021e00c902b0022222c405950904f240b2033c1e7008b0064815801100063cb40228067205a21e4818800b01fa12aca8484e9083e068c0d291a51f7622d4123882880cf01140698049002101160518093003240ac00880031e5a00340698e4301f201140d28fbb00ce140c1e485810b1229f481a8f870576043c08d81d9224e462c3f284f9243240e49a8903680cf390c00c902b0022000c796800d205a254435387df1116202c83280d52d123fbc75e40459c8603e40018f2d003240ac0268011001a034c00584fb0ca201144a8823b093e14da022c00b00063cb400c902b009a0044a1e8581093e40d40f280ac8033004405d81d51dc1004600180111dc2019c0288045003240ac2628451053d006606281a300ce00647dd8087206a000c796811d00223b84819800d2386023c40040c580223b840338051010e40d481980031e5a003406980c3097e1314818902b086618c42ac85bd00063cb4462808f9016536c063404580223b8403380512066000c79680d3205a023c061849f097e131481880452055023e0439035206640b40018f2d00323eec08e80111dc200340d1811f017640aa033c087206a00647dd80111dc240cc23f80d31c86023c03380ff2062407c27d84bf03762d0c816842f018a068cb308126818b000c796800d29120e4c8158559057a3d52043c0111dc2034c6bd8087098e132406280bf03c61342063c61f1f0d0316114800300223b8404384c52056034c79680191f76047424f84bf2062031406081a3001a40cc8e188070fca594c721804d086615644048889158640b41f38fcf0cce40dc22e8132818b000c79690330ab20134219800d00a2016c7218fcf2ca61f84441918507ce088c3fa40878a0a000c79680191f7604740088ee12066003406980872056032c06380c52b5e068c0128e432386200c24e8801019e176c91b40cb80063cb4043902b009a00647dd811d012a00447709033001a034c14080cb00a2016c7218fcf00d210ec49782bb04e6406c102826b108e1f8c3e4965301060edc81881bb2059032e043902b00063cb400c8fbb023a00447709033001a034c06181a3238620040e4837b03463eec0698d7b214224bc139901b24fa0e948144087802202ec770404585d22b0a00cc0111dc202840698087206a14142fa81e901ea00640d1894d033a00cc010812f018603044a584c904e20dcc16a8f2a80330114818903300223b8404390350a0a17d476b902b0866000c7968559009a07a406980a101ea00340658f870236470c40088091086222c4448f3b205a168c24f83e1003203340d9962c819b0aec1a7827b04de406a065c087206a17d428280a101a604a40d0928f05fe0e3c70c408780223b840d9808700223b8423f80452062019c81986310c32000c7968fad098a131c81596090ab24c945dc408780223b8423f80452062019c819863109d6000c796800d03463eb424f84c5205601342ac8433010e148c45a8885118e0f9c95985c2810f0114818903300223b840d1847f00ce3eb4262902b0866000c796804d093e08c431884eb02f2003406680cb0206407c103829d23d63e1c80d8fcf040a21f42a08a6680cf390c080808e808b0044770847f01a6) (q (ReplayFast.packedGroup 6 0x31e6a59006818b088464840bb80ea3f92056c7ab0e920db204dc75f2c06269449d408f88261dec94485c725e1022e7188a84811304e409b8c1c810f0dc4138838706d5021629f96be80fb151c2aa936925f203b2038c059024606e40a4406b846e0002033c06706fa2cb41bf8b2b0a9a1dfc987806b0c322cf49f287112c7e49bc59d406b8d860d2c1a140678c0e1c2ca3a804bacd22cf2024c6ff0e0601245ec804900963ab2028c53f26a5012e02486ff167231442d987692602247449288bb11d6012c54d87870aba158462c853d07a64c6ca748c5e809716cc980891d119e22ec3b48a1b06f602fc0258c590dee283c38883d316f249ec2ad404b8b661e1c29f934c8093014437f804b00ce01240358a5b026a2a6c791930104362474436804c80d71bfc033804900a2012c37e90c90c1a29043ac86cb22cd019e02886ff0096019c4cd90c880cf014437f804b00ce01ac5b580db0d3101ae37f804b00a209dc1ea821b28b2036c63f4067a9c2503409a8a9b046a4c045b8891d0a7e22ec46787670ab5014637f870327865384601404d8c2a0dec05f8d0707a9012e38086ff19320b2a024cb4d29c2328a022c0b9056900fe30694308037313c00cc53b19dd005eb3a94a4802b33c47548c01002a4acc679401586ee455c3df8cf100fa2b141a5959f18f90046592821f167100363068392801738847d7824f1f650026aa982211639000e01680331de50006000800d2069000600b902b0002002c2259031002240bc00184a51dc2017424f897f1f7600247218101002a17740ab400d8006127c00b902b0002002c2259031002240bc2528ee100ba00340048e43020225fc7dd844f206e060427380d303c6142407a85950576026a001c00d0012390c005841d00063cb401f8001002e40ac22590310202020c3f388b7002240bc273844f206e005481985230c6240d40f18018802f0054819800b083a000c79680091c8600fc0008011205e00346bd8559039640c427e8455206e09647e780170fc253dc2398ee1260a071c9538b43208247e200bc0031e5a00548198559001a00247218011205e0ee4000800b007e10740e5903108aa40dc12c8fcf01a6220c8c283e1093e129c7709469034606cc02291c2802b002c20e80091c860004008902f001a114c22c844d206240dc815810109420ee4360851480170024721800101a6002c8158015087610dc00d9032802b005481a800b205600247218001001a034c00b810f224e1f94b29801ba06213f49144017801640ac0018f2d001a40cc99380d0802b002c81580091c8600040018f2d001a16042c690330aea0502005c0031e5a00247218069000200448178099001a005c0b19039003640c408080490016006c81880091c8600348198441002a40d43188b54802b006c81880091c8640cc2208015001600041e08011205e000c00680d303c616345a881ff2a92021200ac0091c86006c8188101002240bc000801702c640e427983c100063cb401f800d093e012c819844101061f9c45b85230c6240d400a95988097002472190310202004481780031e5a01a40008099001a01262c08589206a3e1c087811b03b246749a3970f058640a41d0901e8017006c00880031e5a41dc78580491dc2002c0d181a527563ae47dd404980063c2c000805d1f81006e00080d309fa14d46bd80d30002012477084fd002240bc00b8163207213cc0018f2d093e132c266801b1f0e16542c890350bf214e431790f500963eec0da9412809704740d282908037034c00080491dc213f4008902f002e058c81c84f300363d5c81a401b8012390c07c80031e5a00fc00681d904d23fbc7dd880d034a595a00bc0091c860004008902f00063cb40699037002e40c427e801b1f0e012477080f9009611148198581206a13c40ec810f04d220347dd882101d5012e0018f2d023640dc0c080091c860034a7b87df101646fcb2a81d9205240d44b193048093133c9b1401b800240dc0c0800903be165400d8049001e4c12024d029029640d200dc00109fa40dc0c0800912f24c1200bd0370002005c7c381df00d5005e00680091c8640dc22180031e5a00fc08080830fbe202c3f1850f030200040698fef20d607647dd90350a12019c53e40098002050c00b9033001240c40008011205e000c796800d205601341dc8433094215641f088871192006c22e824d206d006e0018f2d2056004481780092062128400b90330ab210cc00d964d1965006e00b8003264d005e00080d3009100260e7800180063cb4006902d0012005c00090eb205621e481980892d86156423790370f361b2c5b74001802e00048168d7b1c86006c217843112a240cc81b81872072012c26584cd0b0a0e6419d90348097005c721801b205a10bc8198431206e19447e8401b80063cb401f80170012068c008902f205a0eec0378099001a35ec00d8aeb1df63b8444a918503661f9c7dd9053023a03fc3e2813f203e08749538fcf00b62aea00bc0170012068c0058ee1038e07240d9841d211646ac00240178012068c0058ee1206200040258101002d012e008902f205a2bac44a87e70012068c0058ee10002000c796800d20a6005e30f8e42801300048168011205e000c796800d009640c4004910b1c86422c01f8101002d002602590310002077c8168011205e) (ReplayFast.packedGroup 6 0x6662a2815918e230ec6ed8a8b0ed21b2c3c2941f123a332406d8c9322ce23b409a8aad0f1605020c2c15918e2061466587690d961e1449288eb0efe06646628ab3267d06662a28f0b0b8a53340fd913b0b3d06160ac8c711bb6174c1a59165198a169c30d8c97196e1844409822917e22a5480241598626275c66587bf033218640ac81a10626275c6658159030a2eb430981990c3230ec84f8aa3192605e41bf89570d190686b2489c11989061661d818529c604dc5ab418582b20c4c4eb8ccb2bc62ab41bb962a82b30c4c4eb8ccb18760bdc65e818502b2324c0d08bad1ffa5a4c34695e3155a05f40dad64b1981068661d8cbd03320c4c4eb8ccb0f7e1d8c0fd8cc52c9254a437e951916ad056665e819918760bdc0ac4185997a066461d82f706fe324c0acc1592d262eb40c281a082b30dc40cc831313ae332caf18aad02b2592c65f419998760bdc3b88199175a06d465e8a292d262164af190c72a9e457c3db9587192506d60cc831313ae332c6ed81b519260dc40dc88632c562ab43ce41b99c8a30ea0dacc3b03322eb4aa7893f10b634c20ccc199034307ec6624199862630ec6ed81991926553c49f885b10da513ca3b8135043623b4af1804d15590666317831313ae332c3df8763233e2ab4a4881a103325bbc65e41a19bb639520ccc5ad16ad061630c8e2b2c91056637e803f1559054e17f87690d960e14828894b2bc5050e2dc801a8137026c62f875d0dfe245a04dc09b0285052e1ae8bfe8287050c631409b8fae054c1bb87bf030a58ac00d8199183e4f5c1a586ab02963184389876f02b2026a0a5d1650b4e4f5c368814a8333054c361964b18ae06646308c5f0cba054c1bb962b00361d7cb258c570d862e4c76086ff0d821c7c0878a85090a1c44263872f05ce24e20cccb9302a619cc389819906ba0df462f91b50dfe1b9c10d819d95b61cba0ccc10f02fa473c9ab418598be311438081530f7e23dc38683770eba1b040c38c39030a307c0cc866b0546086c00d9623255a315c5c98bbd0e3e043a0ccc7bf0cb654aa0c3c7010fae22ac47b960707b21964a7a4185869617549a1801b216231820a5c14b18bd014645d88cf00a1056637f8c5e82a7054c6308bd71d52317a0abc7112a05054e0a18c6317ae1efc0ab810f02b20d2c60f8a1f06fe30e417586cd0286318c02587bf2aa608a40a98395074e3faa0acc14318c62f5c9a19553045230e4175804b01023fa42f48e3282af2f5c0a18c6305d60dc43df804b143e30e4366815381022f5c62f955304c220f4479954b07be3114570801a829730e4334801a82874acc62f41418eca15141e88a10827f1514a0d41338dfe335a035c06b1811049e3b0870312650496550808d2b7a56da08fc2eb043e477ca5d411d8dfe1b0411194670ce1046e7a887931ee1043e656853b1855040e6958dc5084a36f207ecb2917b604ec60340eb962e034e9598a9a818b352c42e40b5818a2f9203ac3772141019e09b8bc88097012c001c0670b921ddc0698b370c161ef42ef8b390006143c9e486190fba2cecaa681ed00ea2bc43b283a926d501d603385c901a62cdc30585df0eee2ce4001850f279218643ee8b3b2a9a07b403a87bd1cea533478585450eca2574ae3865d142202d4abb8ac102b20c22069c06701a62cc428d80031671034e033924f165e2ce428e800280cf034c59c92b3167a2ccc0338b3107ba1c0436080eb2a9a2cec38980d12da62caa075c0d316724acc59e8b3300ce2cc41ee8b370a361a7459d87bf143d034e59c92b3167a2ccc0338b3107ba2cbc1fb85190d7e034ca8385312c4d034e59c92b3167a173459c92b3167a1ef4599806716620f7428c869d16761d8c380961301a62cb48b28b2b01d60bac58c870d06ee551c84d8b050e3e2cd2075c06716622ce435f96132ad5019e02580eb0e16019c59c40eb9672012c07595070bbe1834b0986ff06962cac38586c3263651d4a5b40eb96662ce40758669165d03ae59c804b0e16019e0758b370d82173c3df9165143e2cac59d8771046e1c4c3ee865b128223f430d8067166903ae2ef83a9007d000e0018b3715e203ac1e9954d0ed62cea001c003166a186c37f92e081d715143bb87630f7a182c9698af1299a29341e9876b16761974abb86c30291000e2e487770ec62a3c99e83d30ed62cec32e95772132000c07e8b372aaa555a001c5c9267a1d8c3bb8a8f07a61dac59d80030cba55dc84c85450c0a58544ae837d064203ac3df8a4c81fb172499e87630eee2a3c1e9876b1676000c32e9577213203f454680fd0b921ddc3b18103151e4cf4001949f22ca55e2081c6ff0eba040a001c54512ba1814547961507a61dac59d84132486000c8c192e482072cd459685c922ca2f5459540fd8dfe1d742a285c90c5e1d8c4ae861100ea493c2b89615165e0f4c35f876b1676571c508899516562cb407e8bd5166903f659b86ff25662cf43b1895d1e062cbc28e890716761dd42e480eb8c0a151c32e870b1d7e1254198899f04ea550206aca0f0a8e4b6c03894be81a72ce43608b3901a61efc06a837116721c141ec851901d6086c0088e9f04ee028c3ec853281d714641ec870512ee278438882eb150a2c6206aca1f165d034e9598b3c81a314ac55593f4819f1d5c4cb8f8e819b1c2448a40cb9a96359a008cecb0021))) (q (ReplayFast.packedGroup 6 0x4042067c0cf037e1b0c074811d01ae07ec68140d78f7e45943bb879501ae03a4361811d19ea33945bd813b0a3616b40af915d19fd057e07486c3023a057c10f8c1304362bd4aaf415f8f7e45943bb879501ae047467a8ce50e022dec09d8c8f05ee0c3c43088c111d607ec68185ad277a21742598cff29da32ba08ed1650f7e1ddc3ca80d70d561bfc111815f168e320463c813b07ba0d9439f811c82bf45943df87770f2a035c0af8cd50f7e1e54355827082bf0bdc11186ff0f7e1ddc3ca86ab02be04ec5b183dd230e2c243388909056623ec43194b3164e07ec5bb9333280a282417380a31271057e17b86ff023a0f740af95472a5a2fea0afc11d07ba338416b8a2681d31b0c0af91650f7e1ddc3ca80e901ae314c632804b18920a242d682d085131efc3bb87950d564cd4472969505a1057e3df8a1f00960a240158081057a489c18f815f03f63a6428e809a863f012c2db82d183f6026a0afcfd706f21854913804b005602043df876321ca43641148bd909a638f41758de91cc20a1c0af82d11cad0af63bb8795143e00ac02596ef188e0fdc62885190b620f5c74283bd2ad90a263df86c3057a07ec50f96ef07ee14c4a8394a305122e5c85142bd8f7e287c36196ef07ee012c61982bd010216c41ed92271d090af6b778c408513287c24f83d92dde14c41fb90a2819f033c33981bf8f7e03a63bb8efe819f033c1448fd7037e459420e80d7063e1e3435587bf0ec60e3c15e8c0317c608dc1cc88590d862fe4074873b064503a609d80e88733459406b831f17c650cc60140e98e2607ec60785ad01d24bca191c2f70ee621944708bf306461a0c29e815522ed0af632d822312ce004c47d8be110c604ec7e482bd17ba467c5ef438f9636004c592431f8ec24e3212fc37d067d079679b80071e6618e479841bfa2ca3f5c14480d70f1a1aac20e80cf04be004c0df4175a99205d20dfc7730e260cfc1bf82ed037e0b2c159898916c207ec0c58b7516e2146ca6941bf85da1c4c0df8cd303f6079400d41bf867e0df4176837f0ce604ec76095470c120e3c2d681bf19520c7c64d41bfad0206fa1c7cae5021e06fe54b815b037e021a18fc51b22b90bb63df876321c9097e12f871322ca1efc3b182ed21ca31da176d1650e0207ec64592f32936242212fc65b12ce23c447091650fba19fc30c84031495004e11b82f70ee6196c111896711e223ec43288e11082218c18f83230d025b7412e825f286a075c167871505da05b40094385a4a2437415c4383873a3f5a06bc777071d033e1c287130ce6033c06b8ec10c121c343df87770f2a1b5c36183ab08220e642d191c50cca0e0c17882ef081a3df21c1c70d06f23cac8dd838287573b0430986090e1a1efc3bb87950dae07ec361916524560eac1dc8fd923a64a34aac84751d8e1d448b696af0de50ee61d68fd687573b0438683791fae49441d682b900aa4f7206bc7bf0eee1e547eb86730dae033c1c281fb01361c4c361822907320eac92883ad0f7e07c43bb87950d5645940fb83831496035c4288edd17a10eae7eb8229074f0eb47ec439988ba10447ec90f72b410e562279558870b1c4c36187bf0eee1e54355804b072a0e140fd809b0b5a07947718c40870b1b0c1ca87bf0eee1e548b281fb0d561ddc025809b0b6e16b40f28c4118660e14a5c41e5846e1dcc28d81e525e61cf4485891110ce240447583230d0a055420195b50c6d0e563df87770f2a012c8b281fb013616dc2d68c19183a0e3ea5c85452a920e1622782d48707413483a8249049e405c8f48ea2819f1efc3bb879522ca1d8c7d2882504860914011802f006e085407980cf06f71534838436fa3a64b021b3cf211e4e10cc792436587ba50842af4363a15e30221b0d1cd021d0d762a392db16d217fa1adc6bd18110d0e928831b22010cee19d8e0f1cc10cee7868f8c85c70c8426e82e302de3832190d6d7278a09541278f18862f3c4c6f7824f1e290bee0058e250492388a174c96102e2009a171c4dd1c1d0b6e0738a3724a90b5e5b185ad19a90b562a2918e85934fdcb689326858f0c6c8dc9326857f1e7467c886328210af6187873f27c50aee7e4810e856f2f8c9598be48567012c29d8b4c85530ddc57042a7969a1bfc5a794ad00950a8e1eb827e853f1c0ca9642918a7600aa13fc02b04f314ec02542718e0a417a137c8f3044619b2136c5b70b62006a135ca9b083a0f641ed8849176204dc6204269aa461e8c7c14257a7663f7a022c37b0089093609c96ec848f1c3415b423ba13a42b211cc65d221908be33c899a83a31d2c0e8421d822a3a0a036c71900d908463bd8e9c840f19748914205ab7251aa100c70d1d65079e2a78fa083cb1ae45f641dd8b6e20720eacaf11cc907463a294b4839f1d94a8841cb90222d920e4d6b52849071e94f8936837b197436f41bb883a4ec20dcc5c724fd06d609b81a883431c0cad8418b831638ac3148191010e285a0ccc1f70119061637f802a82b3548c3d1969c82a71c0c42e402b98760564638802b19961fc464982f922ca169c0c28cbd02a6446c86f95e3036a2ab20a9cc3b030a31ac65e402b8ed2061465e8c3b02a6324c0158b5682a705640a98c70830b0564638913519961da43658785123a06142a38ddb033223b430c930f1559061666081850c32056463891351996) (q (ReplayFast.packedGroup 6 0xe6c6fc803f0d1e0dfcb4982b3150a4f0a01fd4630da21d8c91794510a7a4a14a6183d30ff900ee01887bf0eea1e547eb91650ec600ec0a6803f00ea18344098229075a057c345832080eb45947eb8775006200ec0a68763075a3e2c844855123a62bbc190403f8da200ac3b183f7007e14c43fe868902bd00fe3ba86d10ec600fc0af8689149500fe2ca928f0c4a063c3e791d30a6a1a2c08b832080771efc3ba87950da24594b0d87ad0c22181401d811d05a900eeb0d861122ca4c9cabf8f8a80631efc3ba87950da2459409a8a9b27ee4c9ca91933d0a8a55fc3d6811d2ab1004e11186b322e9002e1d681b6801306fc0098009249e00ec75b91651fae06fc3bb87bf101e00242a28029002600ec16a844f295200c43d887ad249e2a3c5408411093a17dc121845508ba24842ab841d0ec61e041ce83ad23b23f6415c90a701d203dc01f82e9001601d45e88221188d01d6111821f17f1002e00580751c1638e471d8e2f126238d203ac1711ef6093c7bf403f8b7e004446288c90016202c3f2906b1c1653dc7644031a55e00c4853403b8a8a1efc40787771fae4594993844f08d255641d680d08013030c7eb8029029a004c0df87bf101e1ddc8b283ad020e00fc01d807924a20c6c237845d23d2442452585a10046078c2a68243025e18941a18fdb1eba01d40a686ab0012042417c811f03ca08dc5ef410998da326c4af8be6807700a400991651fae05341d681070eee1d8c01d8229064249644128fab048609148b981e7042a03cc1bd403b8052030c8b28fd7037e1efc009814d075a03447d88107007e0ea440786ab083a042410d909d26f60c5c0a5800700764a340a78f391e1237cc0b89208829f053411b814f0e0206640258c1d18420cec1ee824f1bf50666188885f11ee2b5c42e8c6e829f306c63b8c6d0dfe48ca01dc0070502127c40993dd0076053c6f98df51bda08dc07d8ad2829f47f419d8f8d02e24f1a0a5d1651fae1efc0a683ad075204243b1805b240e5ba415584c7045a083c945410986422094121824504762114011912a820f3e2c3fb80d0807f3f5c1d6814d0f7e203c3bb9165020e03bc07881e3048a429c2ce845d0642086c01f8228820f3f5c1d483ad029a1efc407877722ca1d8c084922b14961684836854d020e08a4097863f0c8e18940fe90d9201244fc37e8fdb02960c8418d8f5d16c63354624951918f1052e92c882520e104bead99089048a0c82083c777021216842a68075a2ca3f5c3bb8a4b07520eb43df876300ea1c3431f814f1ef256cc30b810708ea0fc49ee82b882131d8c8b28fd70eee1efc407814d075a0ea41ce845d089e115420880d10212086c114812f045a0c2402d803f0eae3edc37884db1eba2d8c64e819d18f100fe7eb814d07520eb41ce91650a9a06943a8853d0e1a5acc01f814b0096316c6178c5322a6026a0a5c199029632920d2cb1517422e9c0cec37f1e2106661888861118215740a582b30b5a043a0a5d5c910560dfc644412f8eee1efc3b1820b041e44642a680750e1a3edc37c84c72d650426208840f0eee1d8c1909259104a090c8b9821506f5034601991d304860c82061c029029a004c0df80c31fae0e747eb87bf045245940688371101e1ddc3b19681025e04241b492af07720c8422e93030b3904263aa8753060e0c14aac845d089e103c1908a0502120192097cfd70f7e08a48b280d106e2203c3bb836b2bca04bc3aa955908ba0eb419040d1904a3eac39c95e48013158c9c682290d562f4c5e68bd90dfe1c4c3ee823701a2186479c8f1907ba00249af8bd081870e0c0a540138f7e06fc40786ab0eee10740149165026a030c0cc932716da022454d86ff0026257c58181a52cbe4a4c480890b033906968b28089038a069455341c5971606961bf833e83331efc0df880f0d5600a48b283d303322db40448a9b0dfe597c06841999fae45943bb81bf0f7e203c227846108d200a406181350d5610743b185570bae15149279523285216843d687b109824abc7c78199074e06940b9825500960b2c3b0822316ea545c5b041a5875a4bec17d82b9190606945ca419980523f5c1d38fd70ec61e040cc8e371c7638e47108aeb111a1fac8a092fb1bb106660b985bf11921f9482980f701d1030e09a821b23a6030c2a28395264d030e5b68089153608dc5624089960e02245cd813b171103060608fd50185063e2a8956e829f1ddc7eb91650ec6292c074c3a921e5033e79b8f3908663cc2014c0cf0d8600a206bc17102e63c1a014c7bf0eee0de47eb91650ec619740fd839d03e207dc0ba8e3102be00a403a870d2c621824379954301d2544a014c76322ca3f5c32e815f06f20e740ba81f703e238c43df8a1f03320eb43bb87952dde07ec29883f70452035c01494392aee07140e081b1029e4364011818f1ce608cc37d95431fb209b41748ba3196508ce2a68edb2b45063e3bb91650eaa50fc18495130c5249dc374967e82bf3e2c0958fe6805338c432e87770f2a1d8c0af818f2a261d5452181b70d2e550c2ce83cf005106de1718fd8831f1824871854d24ea294c2d086e90d2e0b920afc1b7036601940af854d046656ac0c785a10eae0c242fa8fa30df5057ea89854f0aa2064c548411d8cba1a3c2d186f281d3197476d86ef0d51035e298827f2726004471d900b0876) (ReplayFast.packedGroup 6 0x29941c88148811b0acc02582cb10b902263bf855102ce493404680e908be474c01d83d3138e03f49e685f50c5217ac2e785a703d200cc06080b70112090451d40c182ce0c0c010877f01be0e2c1a48af705a6030438584de816f4f342fa85eb0b9e169c0b3830300661dfc0448241133902269e68197004202dca4684df0dfa499c58b8d4b25d6022205bc02d016d03f63bf855102ce493407485cb00764f340f480f7a25a18b2074c55102ce2374074838b006609041ce8a3a81d300ec9e6877f0aa2059c92688dd1c2258b42a1830300660d248448240811b00ec9e6877f0aa2059c92681e91e16171c99e950c807715440b38303004200b4019877f011a03a497888dd0076114422780f7170652bc0a683ef1d6e474c77c839307160d2483c96051a9657f480c90151f0a2dfa07bc08d02ce1dfc074802d004200cc01d855111ba4934091814d0eca15bcac481670efe154418181d101ee0d24844859281ef07bc1cf86e524ed03a6b0e808c819f1b2413f408d8aa200d4010802d1f2655fc8cc87650c2228448aa408998aa329c0a98c0680eb33b45b985ad19f900ee20892f12b5a1682018c03b2d9a023483d80310112489c928810d0fee441c0119339076a375c1de845712a6237201dd1dd006241ec01d96d9047e4ce4072926d00e900eeb6c800922f641ec01891dd2a8649441578393019e022411f933901be0ed424587c100760f940e596d522da246414c40d79a921eca068c77b242d033e7a9905b01f900ee07e803a811b090c12280232a4d0226b6c837706f208c405287b10f5e4774018917b001201d411f80df01de02342458a15114603ac1c98d4b1e3901d62bc8057158d00fe0f181c280774fec7a9403180120d32014d6e51f31009e2f99615288615ca005c5b7216900263df802900121dd43ca86d1004e489c32e803b1fae1efc3ba879522ca012c3b1800b0062057c06b4031801600c401d803f1e16033c37f91650112012c03a80810eba1efc3ba87950452474caac868f0d2e03dc07480d10a8503de726838301a23872074d1650112012c2d892e901d1002e01d803f1e16033c3df87750f2a1b440258075010200c48b292170aa21534005822929260ddc06890d704d63a140b78e1480171d5437f91650112012c3ae800b01d216c433440e9971e313438f8c2880173f5c8b2837100164abc0f5836880173f5c8b2800a819f3f5c0258075010200ec01f8f0b0f7e1dd43ca86d100621d748b292171c0616c460e8b8f0dfe033c07487550a9a313438f8c2906e203dc068800b8016550c56540f78452524c86b96511bf503a63df87750f2a012c8b287630eae03a4aac868f01ee08a488c92e9061103de3df87750f2a3f5c06880d681d31efc3ba87951fae04ac8e980d6819f380c3a886892ab237f49d58dfa80eb00ec01f8f0b0062012c3df87750f2a1b4435591650ec621a437f807501d2572c9e780ce81d31d8c8b287bf1fae1dd43ca86d1006200ec01f8f0b10d201d437f89ff18322e343ae804b06ee03a4068800b0a86035c0fa9543186e1d542a8819b06da1c7c61340e98d121a2ca0e83210c4a189c4f840d780161a5c91740d1a2ca1d8c0af40cf9be23c9c0af80d680eb1bfc7858c350d56086c11491d306ee033caac868f0d1201d2067c53d21ae0d9461940758452474c068403f807600c402591650eea485c3df87950da21d8c04d803f0452474c03a868f0d2e033c0748545264e018c90d40e98452026c02595072926030c61a88692c9652547b040cfa2ca02042db8e031c9a0b241c180891c3a16543ff407586ee012caac87550a9a151492480c300ea1ff2061c0c3171900fe32e91650eea1d8c01f8a4b03c6057c89881fe818730d41268c3680eb14c4b50870f1ef100fe7eb803b00961efc3ba879522ca1d8c34b815f001500ee8b28775242e1efc3ca86d10ec6053416a85f71242151420c86970d1203dc01d809b007e2e3460c89ff186e0d54613948500c258542b88074807f026c02580810b6e3f649d0851d1d3100ee34480c3029900c602591650eea1efc3ca86d10ec600ac01d8031029a0b5449086970d1200fc2db809b01875334af5403f874e3f5a018d1650f7e1dd43ca86d10076012c0158081007e00c4701403f8b6e16c404d8f0b18a100ee015804b0bd256f404691b9000a59d4163970101be008c54d8c5106ce08fc2d880cf04923d12013c0090f7e1dd43ca86d10052459429d802b0062009c2f495bd011a46e400296752e02037c0118367047e033c1248f451e7e10cc7a1402780621efc3ba87950da200ac8b292170ec600eca31803f0a8a167c06180f701d20204af5806100b253342b894470a62009c66f8a7f0b6e3a62074c7bf168a0bdc7ef914901d103deabb909881d31d84998911b16c20aa49e140c38f7e1dd43ca85450b424fdca91933d00eb1eb408e403f807600c43df87750f2a1b440158fd722ca053401f80811c0637b41ce83ad1c2616c47078c7f05ee0c646f9911b0d221c8c704403f806205343df87750f2a00eca3186d1005645943b18b6b168a2c4c7ef8861118201d420c868f0d2e00fc11491d3018614f4068c75722322a1418440c38056530c2ae843b08660f5c2d48e0116c22dd4296813080eb48bc29e94c31bfa157201fcfd722ca1efc3ba8795168a0bdc368802b0642))))) (q (q (q (ReplayFast.packedGroup 6 0x55240a2802f037a04fc13a8e870df2141c87b8eb70165009e33c806500e2500c1e985c7249e007c2a280530c0a1e94013927508fe023401d8d0480a719e403283f307d6171c927801f06ee151402982772b2e27ec3a9874b071244cc957951280a719e4038801f00a62dd45a282a716e20d54589405380ca01c41f983eb0b8e493c2a280b100a60e4a046d26113f23ab4380808c8163319c5e58d01196202c4ae440b3a4220ae2058c135026e55245e5408da26e31dc5b093b9026a04dcaa48bb280e3171c0044065a03a01949a5892080cb0194927801f0372407457885c700120bc436a8e77282e11e2032c377130e1eb4927901d1d6e0ae202cc037007f1c34332803e805f1c34017809f01ca3c1410380e880a71c34116820f007f09d4074403b93a6339a016ce812c1d008601d8148803f00840168053003e0c0418180a126f600e2016c01f00420c0c016830100a626ec0508039029252e438692ad0c2604fc24b8af10ea600fc3b280590dea09cc1bb83b3057202cc02dc1f101e9016638683770dde14c485e839300b5014e010875306020c0c016801f0e1a1dfc2a286f30df2027c139803900a615b42b783c113ba16840a4850d02d207cc38687530de6143417f905924ed014e00f802106020c0c38687530df2027c01c9573082a105c8e0403f8e1a00fc37c809f00722a041f69268807f0284ac9401f805a1c34030805f00b2533400f924f0c223944271848f198d007e016802100c2017c386875300b200fc1bb82b90efe007ca5485c90f463e0c3ca8329064e0c94aed943f0b46047428490f70de5007e016802100c2017c386875300b200fc1bb82b9299a014c012801f0a8a01942e38ec70de601c4209841126fa1b547c840718efe168423a8169001d019601082ff005a018402f875300b2051c01f8393299a014c0128377020e01942d180fc80cb14c438682b90eca1bcc03287b30ad61ff473c843480cb14c43d18064807f1c341bb82b9299a1d9430280d5250e261ca548cc707260192016c02106060c0417f87530e1a1dfc1bb85450eca3c2c016878b011200fc30291e5115e4b6c943949d2a7a05841c982b9198e0196386805ba1723f4c1d786dd212500fe01f8021005a1d4c2a2878b1e161c341bb85a30de61c4402d806307e601740b183930572056484390b905ce500c9d1405b807e1c3401087530a8a00b43c585a30de61c4478582f5264e40742d385c928060234365839323c21e2410d92b51d5900fe01082ff005a02243a985450f160094785870d06ee016c06080e9007e0a6c03180550aee4c9c80e87a300ca511ca078f4f0dba0ca498240658ea60bfc379871100ca041c36580710c3202dca0740658a623d6c156867a807f1c340108753005a00942a2878b018203a4139805b05fe022400f8f0b072601940588fad00ba407408380fd0de6425c3bf8f5b065200fc2d240fda88e3b145a440e98dea583437c40658a8a00b43c5802105fe02241c980c100b61c341bb8247057203a407e901d0bd2019207ec01f05fe1dfc2a283f300ae15a408389dd0b4205a4194895b125103a62a2802d0f16008417f80890726030402d8f0b06ee1d94a9e8577020e015c38682b9075e14c436e90848183008417f802d0112007c18183010ea61c343bf83770c0a479483e92db250e52740b089f10571022600f870d06ee4ab405c94cb293a15241238a5280b71dfc2a285c92b2a09a2016c02106020c0c1bb870d005a4d1401c805b0ea626ec3798089263e3c2c89a839328061c44046d08721723f4c9d6405b80420c0418183770e1a00b49a280391e161d4c3bf85450eca4b6c2bb87992c1e1e8c046805b016f05a419a83292bb102361bb830306024d1401c87530b0216143bf81e32c9d02261f5901c80e3434c083405b8b4a08441e493a8805b0084180822c804301c4528866500424c9c976807100424c9c2a295490e1a1dfc1bb8765268a00b404483f3040500b601095c70f8602da010ca510cc61994ae3870d0efe0ddc2a2876500b600b4010816723a644444ce950080b7171c89a80db00e23c2c52886630cca1964ae3870d0a8a02dc10d822d2cea1b6466680630f16527402d960f033e023414d85311cfa19ec074408d999a1b6406d86650cb21c341bb8f2b0de24e1c298808d1bd6390406080e980562ab488e40c18cf602042c08f5e816f44d40388f0b2b8e2944386877f06ee15143b2934504061e2c332870d22221b6466680b705722a8455c40b7872642e429883ad212501c652886652b8e1c343bf83770a8a1d9406080b700e215ac1d7839706a244441a040718efe2944060913500e20e3407440b786ee15143b2968f0406051c05b40e98cca571c38683770a8a1d94acd8351268a080c07e805304721b649078ede80e344d4060877f14a2199433180712b8e1c341bb85450eca03a40b480fd06a246e436c9345040601840a38571151e18f41c98107998609fc61f8c9514922eba07ed5c70e1a0ddc2a2876506a24d14101813f07e6014c05b89f10daa104423c40e98efe0ddc07440c194a21994ae3870d0efe0ddc0b381450076030411c80e90efe0752060d5c70eca1514528856b02ce1994386877f06ee0304074c34923224442060c39f068901c638683770a8a1d947ee931504ee048c0388a651e7902de386968f1502) (ReplayFast.packedGroup 6 0x45e22f85308213393c748867d1d4d041e0bc927481ab18543858495249e03542aa8547062a0fb47b793ff15aa2ea410b833081fb09dc32e808b01ee559205bc27916f902c6b49873f21b502b609a804c81331974198409785d64bd2028c0512bae239497b409598962e640548bda812742244b64039828a2654a78803881231d5417a830d026a4c7c3c58994811b02343b4808d264202b448e80b1011a4acc48d90c7114e21b40488099012629143b6809514d209dc083809706fa2a5c05b80bf15c64bf455240978f724c3407e4095812a025c1ac4107937a2474467885b105a023404a8099012628649779477157e086c33c839315c608d42f28ad081fb1c44b1881f88163023495989e70e0624744278093012e0bac14a40ad923a40ec48e886d143222a406d8a68811f04ec00d408d811a023c04ec5cd0011023e511809d13da024c04b8293015a0dc453a88a910e2214c04740ad813a27b405680b1138a02343e080950132024c3d994710c162b7456492c3119a4bba056c093012e1d945118ac915f2041c42a8296813b02c44e2808d0f82024c04b83770cf21c34564810710e6027453a827701fa426c0568d371446065cb55813d1a8903f64e280950132024c56e92c311ae20cc07e41078162271404a8093106203f69778a2281ef5adc060c70d04ee4e5205bd5630e92252a058c1fb011902764548a22811b023404e80b114462b7404a80990bca186c46888d711aa452443a8945115229d406d8a4f0ee256fc3db837d0e22577ca5989ec8163002405b80c1016217244ba40b1818202c404c80950bca00243df8763012a026404988d311ae22ac4198875036a22a42e489af14ba467c97e8a9881d3173c00440c18012169c98380c1009604e44cc80e90d86280a074c0090b4e026404a914f07ae173c4fe40c18132025496188d710ea234445e80090b4e453c98387bf0ec6539c09e88a912ca25548cf80c0816f00242d387bf0ec6024c506897b0b92173c55a8a83052604ec05b8a630fe228e40748b81153a2b7c4d940e98132024c07440b7a63222a204ec08d15da2b3400485a70b92026c00c898102764c1a046c09d016e02343df876301ee0a4ca94895481ef0dc43df829328ea588c303804b12ea00242d38095012604f4977882f117a1584060c5cf054625ba05bc08d0fe200242d387bf0ec6025404980b7052651d4a9486070182173c07b8139034e20bc8a488bd291e157439f830d13fa0f5c50140f78132024c4cc89a7135604ec074c51707ae158445f84b081830254049809b147e12d44db40b7811a1fc400487bf0ec617240498a0714660a4c5c09529135d023600487bf0ec6023405b80c10b922972060c9f7012a024c78082932a52268a05bc7030e022744b258a56811b00243df8763012a024c05b82932a52023404d89990b9e012c4fe8139001627a40d6408d812a024c04b88a910e221cc455883125de26dc99783570e06023205bc009016e172400d40b7801202c4454887111564cbc2e488a9237a025404b8a9906ae2bf4b25870313cd02c600485c9140d02765118761016227b405b879d10ae027205bc70313d902c63b080b1114a22ac8de8917115229d411a8aaf0e0a2be2058caed0132024c97e8aaf012a025c11a8a7506ae1bfc57c409d8126025c047c29715f102364d5964b1325022635e9498807f1c0c5ec403786c2026a016c059045900961e0949e803b00943098377003a07c401380370ef6073405f85452c1e3c2c01a801f005a55fc1ae83cb02d642348d686dd0cbd00de2a2801d2c1e009c3098377004a57540e680bf284e1c3487e8765214255244258f0b006a007c1d88531006e37fc36d8e6e806f009c00e80250c260ddc0e680bf0e1a1514b0795d5284e0a845b486f8803b00d400f801d069a023a00ec01f006e00fc3b2802506ee1514aea8f770e1a05140de80890ef60234abc801d2abd023e00f8027004a00d41bb85452baa46e401b8f77007e1c340a281bd21fa120435b8fed0da6399a046c01f06ee15143b2877b2b8e023418440898a8a038c78281fb272209943bd9512806f00dc01fc1450a8a0ddc01295d50e1a06f424282772d6e0284b3f81f7134100de012861303ee15b42e28377004e1514aea91b9028a00d400f87650e1a42840de958d011214c42408037011e1b6c33d85890b0e16048cb8a2f007e00e201bc0270c2617142b681f70e1a02243b291b9075e00da047c01f06ee15143b2877b28aa0c2410690c0811302fc8548ed8806f1c342e28035004a184c01385311eb62ac42c086db25ae047201ac5c9001100960d885452c1e02241e0931f004a00d40138f0b003e4abc3b280370ef642340f48a87032218b40798aef05b500de047802701120ddc3098025006e548c00f81f70366027417783ad047e58ea04ec0b10571023e9bd8089804e1514b07809d07f6023c04440b1855e1e848e49538813b184c3b2870f254a151497c80bf0e1e0ddc90996ca811f027430983770a8a1d940c6808f0e1e4be405f832d254a02ca047c5452c1e184c01383fb005a02249888e9e811b4464332820080e337841584053869a424a01dcc171861009e00f8027005f492c81392730b8e1514b6d933d2512023c0b280f6804f01941e98071004e4acc1b1402780ca0fcc1f585c7249e0ddc2a2870d004e)) (q (ReplayFast.packedGroup 6 0x1ea43d5879f0f4e044c0498da1039a28840b18d5d0396077e00787ab0f4e0824197954303b33cac11441d1839636820e6c00f1b4206ce8c881ca82c7003c6d080ff02da414c3ef880b02c60c4cb1a41638246058c84e8d8a82c7003c1278da082471d143a1948b222a1a92049c76301ae1b5411493a5020611ac00787a90e8a1d0c3d587a70e8e0d340b1832f0d52048c15a947b0c8e43b4049886f036649d20b1c74711b9044e0818d2b08d6349c3b2875906de3432081c0151942040c6508015001e13f40e28d2b1b4205a4089937b083616042c48dd31aba058c34d81cb849e362a0b1c1d9001e368407f80690f521d143a187ab0f3e1e9c6ea86a1058613e48c881631442449c0b68fee838b1d8c7e941c38eca0f0c25c83fe81af035c0598da682d71d942258fc08167018c00787ab0eca1e9c114937b045a0ffc26780b281af003c3b18d931a3605ac6d886dd0daa115423586731b5236b406b824f0001060e3ef888b0811035e0078d9301fe1ea43d5879f0f4e1f6c8c88db301ae13dc0b9902082d7003c12d8d9282d3111421d8dbc822736ec21e8dce8087010c0208d688207040c0898e291a41044e21184311a3d015e00a87a90eca1e9c6e58d2b083e36f41fb93ab2d2e015cb1e40b18ec65aea007c7430e9202c400783a123e9032e1028392801f02c43a480cb01620ce419781130386003c3488db31b4a05a416982f30f6a1b146d7415d8ec6046623886dc81970eb41d09328801f0eb40e187a90e8a1eac3cf87630eca1e9c6d881810d96030c1788aff1fa6338c20994df016e04ec06b814d287207c44ed800f05b2477455b40c38ec608a406540b1818608a491a92230ec61d941a68d671a96004495996df0b6636b408c80b105a6044c241411983861d1476a8119244d030e0e187450ec6072c061834d23ba41ecb51811988e2099a061c1d109ca03c40e181cb082610740e282f105de3f2c33987a90e8a1d0c3d5879f0ec61d943d38747069a02dc6d48d1b0186102c44688210742369408c8d5911ba251c0b6895b24aa14146f280d70b3250e495f815c8233030c0d187a90f564abc0b591611abe04640e68183053a36420e8cfcb0ec627c41a681f101871ea43d5879f0ec61d943d3814d0185072e3b186dd1fa650620e2c2f103861d8c95981cb07260744a4392b30ec6077c1a681f10389077e0ef82f103960e4c95982ef1f961d8c3b2852f069a071486494c11b59077e0e182f12566072c1c981d10ec650620e8c76303a2550c1ea834d0389072e95981c30e8a1d243b1821b081a45f4aad871103a243340e5837d184257941bf8c2c83a31d143b186ab04ce3f4a0e5d2b30e924334ab8837d2bca4e2463741c38ec61b540e140898eca432404493be838b1ea43d5879f0eca1e9c54d814d01ad070e3b195fd075a36c20c2c7630a9505966a58d40818703ac06b40b18ec608a41a68d1b1ace092c00040518b5a0142015c37d02f2474200ac1c3001217340e180350056005429d809a802b192c148801480a3186c0284015818630dc30d853f002a030c61b802b23ee070c00487f127ae169c61380b10dfe4a743618b8c8187030c0158015038600249eb85a70d5614ec61a80b12c962f3c289804a818700ac0e581c30ec614ec5c687bf2a5102c61fb814f0a62061200ac02b0a76070c00485c91832026c13f80150396070c058817f02ca51d40e88869029a030c303912d1cba07147a841d18396070ca3a80090b4e1efc3b1919f273a053c7e88185838a55b20b2c0150386026c60c80b10dfe1d743df81cb0ec6309c0b2952917aa30da0b2cc1902ca21a40a68c731e9102c63b881c3039606140b281d1016207561d490d883a31dc40e180090b4e1efc0e587632a5230dc30d87ba830b30d40e180090b4e1efc0e5876328ea02c4a94919f186e053c30d84c320ae22e423f90c72b8a1eda058c1c300121e4c61a827f0b4e21a40a680c30c0e0fdc0a7947d1eca096c1d68f3e802b0054015853b187900560c287130ede07440e581c3002a511414881c30012169c2e491f721662bcc6198607186d005601581c3001217340e88673002a075465a40158136070c00485a7039651143df876321ca18445d580b10029075604d81c30012169c33985c904fe005409d936c83a300ac7548291179d072e386802b0a76070c00487af0f5a2f3c9cd8a95005608a436081cb07ee053caa88ffa839700d40e141c5a99e026a0e1c1c3256600aa0e1c291187d06fea36813d1916505468141438136050c5e341bda646247442d803f1f924fc204fc09f01424a2a0dcc30529e106de81d8703180506d602491e080cf019c04d412b939a04ac4138eea818f08a406341ad8726086c42d875b11da3ab47e495f6834f5ae477c41a5aaa60aec04d419d98de3f8c5d2419ba34e3c2ca2541999d5a51643808c76832f1e0473d41099c8e04220c9d2631fc5063e1ba8192829708940a5416fa2361cfc70d403f8dfe00fa0b3c765223254ec8a8857482cb0dfc613408d811a546a0b1c08d24a5058604691a882bf2434911923a82b3007c2ec4153ac5e30220a7cf8907b257420a5c7071fe505262d8950a827f33ac5e1813d2bd904c609d8ddc825f04bc143828d1b1d04be6b182851ac904ae4e68f9b050e3fa2091c1df1401047608e824f04b6412a08ed02520e5) (q (ReplayFast.packedGroup 6 0x548fe8d9902e611646cf407f80e6082c116805f00c608a41409207008200a4021876300fe096c1278d851a6a35fc6a18d8b1f3212ac21b86dd2dca47f46c081730e521a3c22c8dd080ff010c0399207041608b403182290502010401487631a4a34546848d1f01ae1ca47cc8d2b1a5a5b943478d2080e700a4023404f9a42579c10996ac808f011c02780731a25013e12a8226808f003c68c80471ac90106014800f0ec61b54afe81d11a5500a6007876300521b54afe93871a563684059800f0f561e9c10481d8805300a402780430106013c046807f0052010c11480410d2202ca020c2290081028e197834c811b00a402780430d2e1a6c6e587291ba901fe014804f008601fc041cd2b0d2234b43948d2480ff00a4027804300fe37046e286910e52371a03fc029009e010c04186912ce2005423b807f0165020e14080290ce6010c3a287430ec61a7c36e841d010602340518dbf042622343f58f9904aa34f48c98d7281471ca4014408d801e591c3b18dcd1b720b0c0468dab069a0cac1978db503ae356a041c07f0083010412a8d6c80831ca412a8d728053003c0218673009e34646d086971b321a446d18d9d005234e483787450f4e364c0208d972cb61bca020c0690202003c3b18213234a0d34195832f0e2e36546ab81d702c100a60078da11b3a04040148d65008210ac3d587630f4e028c15c8d4b0726127c041828f25b1020e05790c30fd900a6007876300fe464c1148d971a720a04014404f801e013c68c80431b3a110c00a86ab0e4a368c34d8477001e01fc06e404f84b6010c3958d248087040c0418043009e1aac23c84130195024e356835a8107020c0498043001e096c06ec2591ac9020e04980430206112c04180f90f521eac06e8d232cb612e40e1811313d6500207cc6ab0e8a1d0c17080f881bb03740218103009e112c09081810d56048c085810503e614da091c0dd0206112c69080931a26003c68c841d00861d8c6848113034649943f691a502c6579a089cd13001e3464684828d0f4e1eac15c8765138e1d8cb528393032a343206ec103089634841dd84ef0126344c0078d19093e133c68480dd2079040e0e28042809f010c3b18fd300860604049800f0f561e9c2298083009e040c28082e102260ae4158810b024603d2089c4530106044c52380db2a85048e3a3957b2a85044e229808302060b8428080930f4e49c409181130ca221ba091c0430d961d8ca2980428227003c0978d391a660a0c69b410388a6010c35580fb8e8a1d0c07cc76301f1013e22980430d561d143a18763009e03e634f95fc809f114c04182e1009d032eb1b80428107010c35587450e860552027c043030225b2021c093001e013c021846b0225010e3a1874713ca024c02180fb1add010e0418093001e010c0658255008d032e0078d6500e7093c6b04047849635da021c093009e011c041810302d603e4230804302460b7c230841d001e1eac3d382b102521f7c03987a90ec61e9c0f089730196352a094c461111604a420e8d6b081235a2094c88b083a003c12a8d990812365a091c115131d03e66b8800f01f1040e0418093001e040c33993d282431d0c3a384ff0b35020e02387631a561b5402787472b1623749078d1a809f024c3b1806f0dba34ac6b88dcf02d206ea023c047009e34ac2358ca0809f011c007804f010611ac07c4083808e01be3b187650ca21762027c04701261d8c9968d70808f013c339809302d6011c20e806f1a2635c46b58d6f08c2010c6b4818300e7003c6b280ff0ec6093c0418d6102e2359c1a6832f1aa501be023841d02d6013c339800f0e861d1c0398d191a563474690846100de347c1db82491a2a1a4469684f7080e46942cd800f1a321d1c27f8121160234240f189732b1608f4b6d412189fe1ea43b287a703ae074c6878d11022a43b432381290bea14dcac5950f09c101ce0b5800f00e609546cc4073808e003c039846101f309546d04073809e05ac02380fb001e11e403982551b2d01ce20e8673001e09546ca824b1b2635dc3488da3024203e4039812282430b3c27b800f011a40840eb81731aae351c090925e81f7003c69382551b3d011e0b580930ec600540e580470dba373a023c0150126003c3b281bb1a32347469082c100de108468f83f70972133c24f8d231a1213bc02380fb051a21ac0ed8f571a5106ee00a800f0f561d8c3b287a7087610bc6db8d9907ee133c15c8d3b051a06ea0e5cd131ad610bc6b7416b809e05ac3b1912082d734ac6e7841302d31ea43d5879f0f4e00540b4816b00c206ce3ac8a2082471d646a340f9801e03fc07c8d38809f024c00793d30225010e0218d1f009e344a089cd2b02073684059c2551ae1024e059809281af003c12982511a31024e04986ab01ae1d143a181030246044c0d986a52322077c69f41b3ac6e024a089c0d70126040c09186ab0e8a1d0c08981b31a19048e0c086ab0e8a1d0c3b187652bfa03aca4586a50246140411e805b83ee016a0d9d19102ab1a94b1b41138ec60d340aa87630d9602dc0b68113001e096c6a341638ce657f2089c6cb0d561d143a187490ec6464435283491812363428091888207024cb1c81028127040c00787a90f561e7c3d3809308aa34ac6d0811303662882089c10301261154229969a8127040c20e80d7001e) (ReplayFast.packedGroup 6 0x34ba026cc511fbe31fa001c07b00f2127c02680090b4e01dc00a85c90006145c298805f07b21afc1fb962680bf013400485c900f201dc00a805f07ae33aa02fc079093e01dc03d8531002a000c28b804d001217242d383f72ada1b34852400380f6013400485c900be01e42d3807700060054642809b00360bdc09d83d7276901ee04e804c80f301e403b8015009a00242d3807b199e19a466d407b806a0132001c003009a01dc9eb86ab0012169c3f8801500f63164654876105f207ec5b88cfb010242cc08f8cdb05da302a03dc003009a01ec176804d0eba0d2c03b8015000607ec913853119b239b403f808301120f64584408980ee2d7400a4083809a00242d3809b2166310a03fc04d0fe201dc00a8081056501ee114923100f2000c0fd804d069601dc00a853119b2400203cc04d0d86000a03bc0e90099015e2db8014809b015c959804d195201dc06d8c871816015c3b49321123a216ca598c5880ef013465480db190e316402b87692642247442d800328c237fa026cc5900ae0134605821f0d9655c2026c0570d96015c00191d522ce55c448e8135043621b40268877293501d6388871302a501ce35f818680c7146400a405f80be012a02ac3db0029013e02492b08007000c06d8063009e01540019323123a1b2c958903b0e0632a4605801f05f204fa031c04f00aa4c8c48e903b18b1017e29d8b70809f018c02780090b4e000c3f8834b00ee005402f82b316ce2c3c34a8b7080bf000c1a5807700c60534027805f00df00540408069a44e37da031d1350005013e00191351722027404d804b01d2013c00a405f826e04ec5db40558002018c3e0805f195601541bb8bc518ba47ec05b8137239a218cab490d519b9018e62e805f19560be402a8281178a000c00f8ced2d2633b4ae6886111d620c440d8859218e1c0409e8cfd15b202dc03a81a90c7628d431a817702f613ac2908721035e1ee403d838110d5017e02a966500050156606870323f624548a48c5d0006419c06d8caa8007015400180579a0214ec62e4055a566321c3658c5917864ee409b8b70808f0f74900855e800700242e680e9002a00242d385c90006026c5e08c8500360bdc8f783db19f5000e00485c901d20054001805501d2005400485a7008e2e745db82f702920f6c5e140038012172407480150b4e000c5878b6716820bdc8f783db16e101565c8804f83ba3132023ca71294e205c42d81311fbe31ea021c7c1034d00c6332803304fa0c140dc833128b500a6b17865d2cd5003e3b4809b003650bc5ba4001809e00a42d380010f521eac3cf87630f4e1d1c00791dd0062237402b40318002003c02780290b4e1d0c3a39662801f00043a28043009e011c22e87430ec6003c3d3846f0daa1aa48bd80550052169c3d487ab24a2138c15c80311e5e0cbc0614047809e00a402180010f521eac3cf87630f4e477402384572916015eafe81b2808f010c0078763008e010cb46804e80ab013c0218001001e1d8c234845108c6522c023d5fd00bd00a63b180470dba011c014804300021d143a1876308e2117436a86a9014636b2023c043001e015402b80471ba1015e000846d008601a4021800108b603ea02ac0290086000403c876300aa2a842c4948b199a3714037805680ab1d8c03940298ec600a402a806300e73f4c6e740639942015602180291ba2003c6cf800100aa11bc3948dc880ab00a40218dd1001e011e6cf87271b9d00a6014804300021d8c02380552916018cafe804300d3003c02f406382221904950405582ba0002023c581005300043b18047005204640008055244d017e6ea8da10e52372a02ac04300021d8c22d8dc5291657f2023c403128d010e00087a70f56010c1148055045a082c79a4043809e011c000800f0f521eac3b187a7008611b4233847124a20ae427181851a965ac4058404380861d640238001001e1eac3b187a71ade352c92882b8808700048ee87a7001e1eac02182b9008e1d8c0b240478002043400787a90f561e9c023804f0d960e14928848b1e5e138c237846d1b9d013e9138000808f011c00085a700be195c027970080bf169c023800123d2003c3a187ab0f4e1d1c04496450b360ae4158850b05ba25ca027c5a700021d0c3a388390cad011e38886190d96434a021d2510001010600d8b11013500a63a187470b3d000602f80410052010c00787ab0ec61e9c0238229056a018c0008d251a2a346c68b80d71a561b7420e86730ec60d3418982c5107622543948d2d0d1e013a000c7a7001e1eac1148f2b00460ad49bd91d30ce61d8c3b280692c8e096c1278d851b1600046ba86dd00e60dbc6a1817302da361c6aa846508b20e742c28d7f1b0235f46c484e90426076c82a4073883a362c33980731afe594c3ef888b0426104c6c040738eca408cb2d928d1b02360c05f922d02a2225403f8d4280c7017c3d3800f0f5600a402382291e56008c15a937b23a6010433980430ec61d946ce8d191b1e35dc6c9964701ae368436e841d00e6365cb3c84652cb64a346cf8d9b017e018c9168151112a351c03fc7e720a501ce339800f0ec6104c6cc821311261f441a683130589018e007876502e60dbc6a3405f8052010c007876300e608a41059207050208b4031805f00fe367468c8d771a72365c6a380d71f3212ac21b8da12dca)))) (q (q (ReplayFast.packedGroup 6 0x13c005865d0f021dec2a6841300f601dc0428e052ab61aac38895850cba1dec2a680770826478c2d24059a566013c00589bf0cba1e040018059010a1dec20982672ab61aac38887190e36433c86986190c364c4c2e581fd24b61672042c65d2a8608fc38d85d0809f013c04282f52646247442d92b11d5a525c1854085810a048c959804f05fe0214051870b05ea4c8c48e885b02064ac401f81bd061a5b7c09e8b9481470214306865d013e013c18183010eaa171405d4085809e0c0c18082ff2646246c863891d119e216c48f865d0eb604e404f870b014606949c08eaf092a000c48a89d5010a00fc0db861107ea50da051c139009e04fc00f801506060bfc3aa86cb25661e0496480a31f3e050c28e93f30005028e3c086dd0c2a1c2c365878102b2049484a8ea1064e028c08e413f8d964acc92790c9036904e602782ff264606b448e40cb80ee5adc242959d06e6121413b80ca8253197404f80df01de09cc9a0404f8cba5154027410795360c42043c53d0a7e021c00140ada3aa2474436885b2ae202b4a4b40f58c3203566028002817b1c3c26f80bd09b1031659f8002817309d4755409186f21854085408d8bf2000a035d3c325b101468488b84809b0f5c00a4039809a07ec633803919622f2c05b8137239a452452f804d011a319a026c0391962319c05b804d00a200e405c405198ce00e465893d9018901365e5813701e900e60268039179602dc0a880d518cd013600180b718ce01345e580511a0a093406a8cf727b2009c00f80151922064c0944051816e319c0268bcb026e0234a7180db192101360fd8c67280602dc1b88afb1a0a3bc402893d901b601343ce88ed1922184c431893f22be538c937837d026a30244e495c7002a54fc0488a7f1ca901466828c67016e000c00e805119ee0724673811f02761784251806a81eb041c9cb40d5826e538c9718c91295606a201cc1fb007203540fd80f5017332c4633810701724e5a07ac70f03f6341447780f516f903562a680b7210e319c00e8cf7027604fc043c1912616510404385ec80730de46828609016e2bec026854701aa32c477481912baa53749cc803881ab02dc682804d15f6035409c408d96fa2f2c37e808d0c1605240a980cd1961054e524800282934aac046cb7d179604dc37e8cf70292180c0a88cb1239a216443091bd1062413c0bc92cf25de02341458c1482a34f6411a90868293000c0a48cb127b208bc843414999ee2d2c5e5410799620be45be908702922f2c524813700060c34303849510c220c408381a88293421c9ec8cb105f22df468280bf0172007467b81c912e24ed4af98002817305245be406b98ce036c0358c91218a2f2a035cc6706e22bec06d8c9102a237fc386818b04ee00b402c95610172011482180fd152e0e6c0354151982a5964a9641498276007467b4139acb2319cb00885c8263186c8db892d0e6e53ea097c76112590136098804d17964f6467b81390c5e072499d824d0e821e740018619106652049bc404d99ee4f640268cb129de319a026c1310c5e04bc026413fa72e32c2098d33b0c5e339c0e490b2825f18bc0e4861b19ee4cec9ec812f19ce1c2c870412f8a36047c63340f581ba2bec028800303e2064404381f701ea0e94246831c80a333dc1268051179504a62db933e82471c3c306808c82431ca49fc40ad9f92473410d80ac823f16b409d915c80030004a9d4071800201c208cc0011eb1044e0008a1082230004ab1410d800251c2085c001201104160008a308207000430741018002550207dc00114f103e6000833c81bb00048cf40d7800243c2067c001072d03360008f6881970004a4140c380020cca05ac00106bd02ce00090e4816300049ea40af80021982051c001075d02360008a4081130004577408380024e0a03dc001223101e600087b280ef00043ab405fa7fa538c05a404d9dd2000a006c6070005002e00a805f001a002c95991a70ed201349e192ca809b4acc8d39301123a499c09881b68017017c9598781002a002c2dd819b168a04d406793b88017002c02f9301123a39fc42d92b30eb623b4000860b0f821bf47b4944f0b064b1a005c015256600340058003289601340d08c0e809b4c0449288eb267d002e959805f002a47c4a259301124a23ac026903f168a002c645404da56647c4a259301123a21b448f891b0c0a003409a92db00ee01341bc94f302f2064495987810eb601e403d8735019a31da03dc0cd193501de09a91f12566512c980891d1e0a08ac02f92b323e2512c782885b01aa01dc48d930080ef1e0403b8735258d01e615b91c717d101de0ce82a6809b151c302839323ae3ef200cc0f30f1d003602f92b3002a003400c8393043601342da8c8b22fe4e22026c39304364acc3ad9301123a0664476401980ee4acc006805f002a512c9808019123a216c8f64019a98e000c3b480190a8e01e200cd2b315360064980891d10b622ec026962900f6000a00cd2b319162f1c6a8801880ff531c001407b8ed2153403cd673228501de00692b30f02512c7e986dd032e00742ec400d83f600043e08377256600543868679214251c430680030ed200345dd93091765003600087c106ee4284006821b0cf2017c9598781002a01dc63f8fd3271101de2d793e880bf1e0436e80150d9e1e041a6804b244e) (q (ReplayFast.packedGroup 6 0xec066870d0282500c476890906ee0434096809a81270504a0188ed121223fc049800a80eb01cc0a0940311da24fc01d80d5024208d405c8491145a02cc5399633261e02b430c811324de0542039c141280600ec0398121092a0b642878aff275901ce38681412806245c00580cd00ea01cc00a4075819a00ec06a818b01661c34a018141125a46f400581110e221c4c03a815104c6197495b835308fe126c05681590252274c16841598926073a088c1110077056404d867902b2026c001940300160504051853f125a24543ce815d229a22f44198123007603320acc0032806050406a861b11da24b449f914d24de05440b187111dfa1cdc0ac816583e2237a0b1c70d2806050495b8a8508fe02cc9f38bd50146007c056412d95fe4bca090c7110e2658fc0a8411183f6026c28d849f001605040968015004e028c094925d02221864865847f120622b44888aff0e59044625988e511c622ec7a3406587a60194094409382a2024c3b7865b0e264d9c7f881210e5d00ee00180a30a7e044401f80eb00764e7a082c09b009e04140a0c6ff0015013e30c804e820b026c92780150a3a500c72a85b7016d0266059892d229a431c38580990006186c935803f24ba438204cc281013205449ad926e81331254303865d01324e040118033042e041209fc281027e026c92780150a3a0504001800b28061ac435f93ad1f9a05420a0c09b0502493c00a851d0c2204fc05980d50c36002ca0186b117aa39540a880ad0b4e05042a2961482c3146c066415d86e61c3413b807520762bf449f914d02b611fc2f38179262a0dac17f837d29b202b20adc485068e19741be930d02a1056601f861b02b24a7405941598c3609dc38680db00ea02b43b887b7127e40ec005412d8d7e1c044d88909114e0f644bb821b0eba107438080150a3204b4173956a825b0ddc93c812c82031dec2a2870b0cba19e408041578d7e00520aac3d90029054e066822501a500e628b80148017002c01c405f8016017a03ac00b00e9031e00580c680cf002c03340958016025205bc00b016d00ee005803a82a3002c60441498016352a0a1c00b0d8d04fe00593a68273002c6744129801659ba08ec00b2855042e0059086820f002c9ec40f580165962077c00b13e9037e00595fa81ab002c51240d380162ff2066c00b1895032e0058bb4816b002c5c340b3801630c2056c00b1849028e0058c54810b002c603407f8016304203ec00b13dd01c60058c8c80d7002c64f404580162faa021c00b17b500fe0058b988063151c001402d85fe01da007c60d0215002e00786cb23aa246c86389230fae00fc016800b256607ec0188045015a32bc021810e808b003c959809b18ca010e389941f2c4203d2018c00b007e07ec365802d001e4acc0218045015a00c2022c09b2b223192021c03f005a002c9598c9b015a311a01fcf2f0e1600b40219323123a1b2c00587810eb6040c476803f27e24fb40db8f9500d5010e991891d10b61b2c016800b1e5e1c2c92789b50206005403e81a50b6a01fa016c02d008608a4005839307660372021c00f0016036c02187810daa00b4114834d20d1010eaa182430e725892016c2770e1a002c0d1800f0f0257f436a89b503164754491883f1bfe010c4e780450059010e10d827705020b9c17782a504ba09840ad839b15124172005c043256602140058027014601c400787812bfa4ee49aa8b9f18fe1c040df812318ed028e02180850016009c0694085808601c49599323003e247442d80850726086c08340858086007c365800f0f021b5404285a7036902169598a9b029a010c7ba8123219101c6959800f18ca4c8c48d90c7123e010c3ad926f0c324cc462381230136013e30d80d48087003c959804317b2535463240439e5e1b2c8ea891d10b64acc021821f172a013c0058be3249e28a4b6f404fa566087c36580db17d2459c09b801080871b2c00792b32ae24e2402194d517c6036c5f44043991e036c6574031821e32bcac88c9a801f00c40078f2e806300c4027800b00da1c2c32e809f001e1dec209874d0e3601c4294860d0b96010a038c0310e16003c3bd92b3009e002c209874d0e22493c03880850b561b2c98990cc810b4accaee8c0280e300c4385800f0ef6013c00584130e9a1c44980891b218e4acc5bc8d0b0c324c4c602962100050146385934907d2063a018c05900a200c202cc65d013e037c077827b26810146027800b0e1601241b8865d05fa125475883310c0e180493a877b016900c6018804f2566002c3858049249e4324959804f00165414209877b0cba027c00793011236431c36580511916026c14f8c0e80a3000c9d7962106fa1c446f3818e80634acc027800b249e1c2c0248371001e19743c0875b006208fc02882672ab61aac0ab40498c1a0332007c059150a1c4413b865d090a5adc1b9870d009e002c3bd80270826003c0658fdb1c0a01c435582e700924d62007c12300b209dc4df800f016602fc4e783a3152d003e02c823500061974959804f0016009c542871106e600c404282670d56434c30d800e80b31e0402792b30016047438886cb00b2048c8ea891b218e028c98990d32c42186400184950c01047632e852481471b2c8ea891b218e1da4027800b08261dec02c81290cba1ee486787111d0e08fa02cc0590726) (ReplayFast.packedGroup 6 0x184c0058025004300fc01080b4804b007c00cc149003100860658225004100660028611003e03d4309800b014a006402180d300434ff40c2813500590066005801928de02cc05b813700d6452ca39401981ea05f4769885d0129001601a801900424d2c015801f028e001405b814904523f4c36e80811c7d008606d80190056051400f8107028e0f4c022802107d629b2010c0370056036c00c801f020e07ec010905903e20f4c022856d016e051c09a877f0a8a527c8e594a1004a07b410e91b9078e03ec09680b101f205a417a83370a1a446c1668057013500de01580db0032007c083814503f600841e980450ada02dc2a2924f00e6050c02b80af199a1b4c7ab8171216d008600f83d3008a15b40a381450a8a27741e08a6c8033006406d802b026a007c083802115e2261c0e380b7280624544999149103223ac01b817702e618ea00cc01f0056036c0108af1130e002c2a280192a3a04fc0a540458016060453580df1f8e035200cc135008602d402295c9272e03d400c808d0242263405e92768057548c015402d87a640740aa402b9e16007c083800b0efe1514a9e857702ae58441e9802d008601f403f817100da00ac0228fc700ea2394b4a815325f24c7c4cb80770cb2377a03ac8f321764cac0a98151263e4a8a036c043027218ec4ec88e6805b15142bb83d32a7a3c2cb08800b02ae007c036809b02e201d401686592102549431d407580161d7408380b300ca03344f18b21051a447a036c5452a3a002a032c043069e1d740a080650136041404c80a280cb004c32e875d008605040a48aff012d01760b0809a80b705ac03187328053017406d802900b357f436a8031869a031a014c0290e1626d402c806d00b500a606d834d00ba00c406d802901a2019430992430a8a5854509406580ba07ec01580db005208a40a4900300a20a7c1f2405181364974051402980ba00a4018d5fd0daa031a014c0db00621eb44da8165005100c606d8031018226d40c488df005100c602e865d06ea1e840f880312d020ed491a81f702be4b72018c1f10ef6017432e80b701b60dd41c381f7074200c4a62805b1c6208a40a484191dce3c740618fc51c6615fc0b68f808063017432e802b06ea06c48c081b9047e4544aad86e3025500ae0fd80a10a1e017403a80650062021406d82b700fe01f407781710c2a014401580c08143017403f806500ea186c06d82b70ee200c404280a101a61854060817926ba2354467894511ca1edc93786330e2205445f78b1d27d50286005849f00ba01fc032861b006202141ee94f9006201745f780cf00fe019430d80db056e1dc4a8f8b1d02a21974a6f87110d82451203ac06500ba01fc30d805d0062019438580d301de002c04283dd00fe4feca7c406580ba02840058031010a1c2c06983dd015a03bc37e80bb01b60adc1ba8061000604b430c847f0dd212bc1b59371114900c602e807d00ca0284385803080cb017430980db00fe01f403a870b249e03040c4818d0c36151405b834d024a4be404080ed00ca39c4286816880eb0174077800b0d8202e402e80db056e492c03a825f02a102e636e8531029208a4809403186ea02ec01895d50c260dd405d80b903723bbca6e40cf80ba03d2050c0bb01410306060837500f2033c078946f074a0da496f87550e9e1d4c070923f0de5033e078946f06ea140c28283a506d24b7ca0740c1818226d402d40a1815a033c05080d901c6039407381590206282a067c0ad0182016c0898159025a1434a2640c186ea09ec1b6836b0ea659da05cc0b9022204b202ec1fb00ba02ec1ba827728460dac05081130181017602e83750e1a09dc98a89b506d61d4c07b405d80ba05e406781830076002c00e86c10dfe047400d826f0ce224fc478914d29fe056a067c03b02f20174085810d2bbe1c44067410d80ba042c0bc800b0eba0df409840cfaa4204ba05fc061021a000a02ec2770e1a02fc30a89cf019e0172086c0bd021a282a0acc0bb015a0562070c0f101c2039c42640138026048c0cb40138016042c0cb8151031e004c01d4197831e002c0a881491cc63aa4021406ba2de01ac0d7408d82420232054c0f5007e0254a03406b808a02a4035419590923c6a0bacdf702ea3d320c9c53b0015064602a814f1092055409b8bb0831f28f40fd809d01d5061e06681370195052e005940302ae052ca588063030d062e75284391c59001e00393fd0129061e4f9803e830b1d7415f41838016088c01d8148829703340a580d2805b1dfc016408d80c2023200ac447002905ee224801482eb109400a4173886e0052040c081002905c628e801482d71b3400a41698bb618b20b1c5db22f105762ed819e800717ec00141598bfa000a096c5ff0005048624a80028227126400141118936000a086c629000502f631580028177064400140b98aa6000a056c60900050296302800280c3153400140478e0a011a010c06100410066385801880eb0dd403a408b937e022a04fc0a502e9024e3bb892680eb53244e440738c2202ea032c09f1c950176b408a9680770504a0189170076002c38680730126197403280150d7e061c0668607024208d424a8491275a02cc2879633228e378c05e80ad00ba073a032c0930e1a500c01d800b00ea033405c8711256e11fc1bb810d013601944e940b980ea))) (q (ReplayFast.packedGroup 6 0xa6001817f000e00242d38001029a046a013c00300161d8400485a70002328cb6f91cd10c2218c475956919a6048c00d8171009e18ca00ac00b0446001c00a4013800e002c0098223002a000c005801304464d0c00380010052009c0a6806f16d5009e001800b04461fc49a180070002009caff8c8b02460fdc63b814d009a3d2a013c0030016088c9a180090b4e1efc17b8257276a01340159553004e337a015c5df000500a600187f10052239442d88bb0006002c00485a700023f7c186940b18fd00a6001934302e200242d3863a804f003406b4013800600640bf9343000e00040a68f1d045247fcb3a80130d1e2a1200cc007001614ec00ac0011535003e00180090ca242ac003c003000207dc0f881a3001600242d387bf000e037400787970d5600640138171267e186c47288e711d223ac01488a71176225c3eb8127002a00ac08f81948057000c0d181f103ee000400387bf01ba003c3cb86ab00120064013861b0b4e00a499f88e5114e22ec473889711d21f5c00588eb024e005447190c70fe20de4017940502aa0b9c1da837d22be31fa00ac00302e200242d38001098600ac00a802f0e02501425b890301fe00f405592bb2d0500be5fa808b19a9009e001800703f60004004800f00321efc3f880dd0016169c00d8031098600bc46188c11c3e018c4318127004e31d4a1a8bf7043637fa018c00303f6000400d87bf001e001c06e8055009a337a017c00303f6000400d8007001200643df81f706f2002c2d384c31182049c0178983164603f4049402f8006003c3df81fb000e037401780010012009c83f91051ea100660fb81fb06f202b405d80bf070e09ec1b5400780060064018800700161d8400485a721661b0c0008cd3006714ec0054031803200d4019800303f6002c3b080090b4e00c44dc40358d86000a00cc1fb021e07ec00580190a762dd2018c0e91c3d0066001800b0002006c3b087bf027600c48e6801922921bf448a40078006002c00485a70f7e04ec8ad800702dd00ce00186c3059500c6001800b0012169c000802721be006a017c00301d2000c0fd86c30a61009604e800280470bb4001400b800600242e680e9013605c4001800b005e4f5c00485cd009616140748081004a5b8474d96a10a6245847038ea500021efc0488023153500be00180090016012c3c980e9010217342c2802f1ce239b4298804f0135008e0018777014e012c07480810012173404d8001029a00cc7038e890046053c30d800c801700940018031009603a43bb8081244e00dc9eb80a71d3600d41ce80f309fa140400586a30212370c6114037800607c400485cd0eee1efc3c98e6d006a13f427f84fb0b4a39ac03085511c4e058c06e8fd0806b000c07480090b9a5022018c0030012173402580e900020534018834b21120e748969227013e009400183a900121e4c3df80811d36381c08a8e5d12da008c53e811903160032012c025000500ce001800901d2173429884cd09960082018c0030002053407480090b9a00bc855887a805f000c0749226805b02040b58e9a805718cc44c817a805305c43c84027811e026a011c00300460096074816a8047000c0748003000201040b8802305d62c0c4098a9b07ee14c40c890a48047000c000804102e2002401086fd0b4e1ccc70b891080430754001401d810205ac703400f81d2000a005c003048a02243a893ee800f1bf400c40038002003c00181930086028c99d81410016026c04c800b001e064c99d814111da2424021938d02a2245447a82eb019a017402d87310e22001a005d33b001e064c0a08915117a23d4051818f0f820074048800b0292011c066401d831e064c007804300064cec9c6815102821e7441988ed121202cc01f801d019a0194005401d85d6016c1e680c48007003c001401986f202b403c401382ea3d2a007c1930075000e01481930005001e32e81410086000499d93eb0d56002c0a48671012e04a2001c37100024cec00187c1031e003c054400380024cec01f8141126623ac418809b000e0184009861901d601440d4863b02f201740068002802700040518141267649743a0400781360504000933b126623ac051925d267d000601a80071fa6006400e837700021f047458020800300d400c801d0076004c0058007000202dc37f817100ce538c0384019806a001c00086dd0061004e012801900261c3c2668af10046253a009c0270032001c0098af12155008e09a80350002008a009c019004a12e401a802b00260124080402b800e00648558027804a006401a8007003a00a4385802703f612e4a0480f30a020862013c70b0c22001c578894f22e2070485440258032001c01a80010a62171478b80d10025008e083805f020900860038f0e8033006401a80070db9007e0aa90a4803300d40008052800f009c01a8001005e0162002c17100c6337a000c035000200cc0118545000a007c308861301921dfc03d808301ea002c0528a9f02ba00640104001800a184400f80f52806184c3bf8545004a086ca3c800102ce454480e85a7016e184c00f86110c1624cc00388eb030e00ac0334025800a184400f80f50c26500c005802502f224cc0108831016e06ac0d48137012900960028611003e184c2008024805700e431d40218c26007c3088020804b0014308801f01ea) (q (ReplayFast.packedGroup 4 0x4ec165818f0012169c0088b7516c2526c009c8e52d29004600180050002002c09d800d002203a442440118006002c002813b0446217415986c1002200242d3867111f22304043855a8023000c00680070016001409d818f00121e4c114801100260a7c5928b23163e1b0428d83dd2026045c80640138006001c1a5800b0a762d12006c00b000a04ec00680150006000400587bf0022217415980dd00250056002800b0002008c009c53b15350036000800b02761bfc9e180231535001600180070696004c38186ff000a2f8c00186fd0012001c00585a704ae44e40068020800b000c37f87010dfa002400585a7288a005412b800d16c2000c00486fd288a169c00587010dfe005412b800d004a000c37f80e90009005600180070696002c00485a7002a003486f93bb1186218c186831105ea086c6378e8f129500560018007069631da009c0030012169c0b7800a801f000c00380090f26005c00e40058a620014001800700121e4c0b5802d23723dca003c003000e1efc04940078032000c0099343001e001c0008015004e474c8ff90471e9605cc0344027800e00040a68f1c802b000c0bf80070012169c0009001120a046a009c0032686004c007800b04460054013802902e2177c001800b0012169c0b7810f2aa604cc86f800d1d81) (ReplayFast.packedGroup 3 0xc0058005000203a40198b6b000e5b7c1bb80230e1e053454d800e800f000c0b580050002009400d8171000e00243c98081001a404c43c8e3e801b000c0028001004a006c0b8800b000e00243c982292cea008c855802c8017000c0028001004a006c00380090f26002c0068b5b19a6088c36080e902e214c401696752025003600180e90006003436080050002009400d851b0012001c3c9853107ee007a006c003000a0004012801b0a36001c004879316d603a42989227005900160088003001a002c002813b0002063c09e80090b4e01045868a9b07ba1b0413780128023000c006800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38929 : (runProg 6 (evenMask 217) (s38929,get4 s38929 0) p38929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R Z7526 u28 28),(R u1 Z3 1)⟩,⟨Z811,(R Z4270 u90 90),Z811,Z811⟩,⟨(R Z1764 u114 114),Z5270,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2347 u125 125),Z6743,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u20 Z161 20),Z3632,(R Z7744 u28 28),(R u20 Z161 20)⟩,⟨Z1076,Z4476,Z1076,Z1076⟩,⟨Z1873,Z5468,Z1873,Z1873⟩,⟨Z2635,Z6857,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),Z3787,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z4704,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),(R Z5826 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7023,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z618,(R Z4023 u76 76),Z618,Z618⟩,⟨(R u63 Z1568 63),(R Z4921 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u107 Z2220 107),Z6422,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3071,(R Z7205 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3443,Z7581,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R Z4306 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,(R (R Z5321 u90 90) u114 114),Z1820,Z1820⟩,⟨(R Z2423 u43 43),Z6765,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3666,Z7804,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z4528,Z1108,Z1108⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,⟨Z2661,Z6879,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z4774 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u56 Z2050 56),Z6002,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2881 56),Z7087,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z651,Z4066,Z651,Z651⟩,⟨(R u96 (R u80 Z1640 80) 96),Z4961,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u107 Z2239 107),Z6526,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3201 126),Z7261,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3515,Z7618,(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4344,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1836,(R Z5363 u90 90),Z1836,Z1836⟩,⟨Z2485,Z6807,Z2485,Z2485⟩⟩,⟨⟨Z294,Z3713,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z4568 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,(R Z5681 u114 114),Z1955,Z1955⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6897,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨Z1389,(R Z4805 u76 76),Z1389,Z1389⟩,⟨(R u57 Z2100 57),Z6114,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7122,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u80 Z689 80),Z4103,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),Z5029,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2267 u43 43),Z6634,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7347,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R Z7688 u28 28),(R u65 Z70 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4390,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1856,(R Z5398 u90 90),Z1856,Z1856⟩,⟨(R u121 Z2548 121),Z6835,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3757,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z4650 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R Z6961 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z518 u43 43),(R Z3992 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1485,(R (R Z4853 u76 76) u114 114),Z1485,Z1485⟩,⟨(R Z2162 u46 46),Z6350,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7148,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4227,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1734,Z5212,Z1734,Z1734⟩,⟨(R (R Z2316 u46 46) u61 61),Z6723,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7504,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z7533,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4276 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),Z5285,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,(R Z7752 u28 28),(R Z190 u84 84)⟩,⟨Z1083,(R Z4491 u114 114),Z1083,Z1083⟩,⟨(R Z1895 u53 53),Z5483,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2642,Z6861,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),Z3827,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z4737 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2792 62),Z7040,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z628,(R (R Z4028 u76 76) u114 114),Z628,Z628⟩,⟨(R u96 Z1582 96),(R Z4937 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u107 Z2224 107),Z6438,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7218,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3449,(R Z7588 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4322,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R Z5330 u90 90),Z1824,Z1824⟩,⟨(R u107 Z2438 107),Z6772,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z267,Z3674,Z7813,Z267⟩,⟨Z1118,Z4534,Z1118,Z1118⟩,⟨Z1936,(R Z5560 u114 114),Z1936,Z1936⟩,⟨Z2665,Z6884,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z4782 u76 76),Z1370,Z1370⟩,⟨Z2067,Z6018,Z2067,Z2067⟩,⟨(R u56 Z2888 56),Z7093,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4076,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z4992,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2253,(R Z6542 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3205 126),Z7278,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,Z7625,(R u1 Z42 1)⟩,⟨(R u20 Z971 20),Z4350,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1844,(R Z5368 u90 90),Z1844,Z1844⟩,⟨(R u80 Z2490 80),Z6812,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z298,Z3729,Z298,Z298⟩,⟨(R u7 Z1145 7),Z4583,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,(R Z5693 u114 114),Z1960,Z1960⟩,⟨(R u56 Z2683 56),Z6903,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z3915,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,(R Z4811 u76 76),Z1393,Z1393⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),(R Z7128 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4190 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1698 65),Z5040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2271 107),Z6674,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R Z7695 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z4399 u114 114),Z1044,Z1044⟩,⟨Z1860,(R Z5410 u90 90),Z1860,Z1860⟩,⟨Z2581,(R Z6841 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z327 71),Z3761,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1183 20),Z4655,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2755 117),Z6978,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4002 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1496 u125 125),(R Z4861 u76 76),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2173,Z6370,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7154,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z746 71),Z4235,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z5229 u114 114),Z1739,Z1739⟩,⟨Z2323,Z6727,Z2323,Z2323⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,Z7557,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4286 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z5296,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2391 126),(R Z6754 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z194,Z3647,(R Z7759 u28 28),Z194⟩,⟨(R Z1098 u30 30),Z4496,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1902,(R Z5497 u114 114),Z1902,Z1902⟩,⟨Z2646,Z6867,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z367 71),Z3831,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4744 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u56 Z2033 56),Z5966,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2825,Z7044,Z2825,Z2825⟩⟩,⟨⟨Z635,Z4054,Z635,Z635⟩,⟨Z1591,(R Z4944 u90 90),Z1591,Z1591⟩,⟨(R u107 Z2230 107),(R Z6454 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3114,Z7242,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R Z7592 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4330,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1828,(R Z5338 u90 90),Z1828,Z1828⟩,⟨Z2459,Z6795,Z2459,Z2459⟩⟩,⟨⟨Z285,Z3689,Z7827,Z285⟩,⟨Z1124,Z4548,Z1124,Z1124⟩,⟨(R Z1946 u46 46),(R Z5575 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R (R Z4788 u76 76) u90 90),Z1376,Z1376⟩,⟨(R Z2077 u120 120),Z6030,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7099,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u80 Z679 80),Z4084,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5002,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨Z2257,(R Z6562 u28 28),Z2257,Z2257⟩,⟨(R u126 Z3209 126),Z7308,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,Z7635,(R u65 Z62 65)⟩,⟨(R u20 Z977 20),Z4364,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1848,(R (R Z5376 u90 90) u114 114),Z1848,Z1848⟩,⟨(R u80 Z2498 80),Z6817,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u7 Z306 7),Z3737,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z4627 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1965,Z5710,Z1965,Z1965⟩,⟨Z2700,Z6912,Z2700,Z2700⟩⟩,⟨⟨(R Z491 u90 90),Z3966,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R Z4838 u76 76),Z1461,Z1461⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6166,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4199,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5197 u90 90),Z1706,Z1706⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3594,Z7723,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z4404,Z1051,Z1051⟩,⟨Z1864,(R Z5448 u114 114),Z1864,Z1864⟩,⟨Z2586,(R Z6845 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 Z331 71),Z3775,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),(R Z4674 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1992 7),Z5769,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2764 117),Z6990,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z555,(R Z4008 u76 76),Z555,Z555⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z4877 u76 76) u114 114),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2183,Z6394,Z2183,Z2183⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7163,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4254 u90 90),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1751,(R Z5252 u114 114),Z1751,Z1751⟩,⟨Z2332,Z6734,Z2332,Z2332⟩,⟨Z3378,Z7516,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3434,Z7566,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z4291 u90 90) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z5315 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2401,Z6758,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3656,Z7798,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z4515,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1911 117),Z5535,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2655,Z6874,Z2655,Z2655⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨Z1358,(R (R Z4768 u76 76) u90 90),Z1358,Z1358⟩,⟨(R u56 Z2042 56),Z5986,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u117 Z2863 117),Z7082,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z646,(R Z4059 u90 90),Z646,Z646⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z4950 u90 90),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u107 Z2235 107),Z6506,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3120,(R Z7251 u28 28),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨Z943,Z4339,Z943,Z943⟩,⟨Z1832,(R Z5356 u90 90),Z1832,Z1832⟩,⟨(R (R Z2479 u16 16) u64 64),Z6800,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3707,Z290,Z290⟩,⟨Z1128,Z4562,Z1128,Z1128⟩,⟨Z1951,Z5661,Z1951,Z1951⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6893,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z453,Z3879,Z453,Z453⟩,⟨Z1384,(R (R (R Z4793 u76 76) u90 90) u114 114),Z1384,Z1384⟩,⟨(R Z2081 u120 120),Z6058,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2941 57),Z7103,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z683,Z4096,Z683,Z683⟩,⟨(R u1 Z1666 1),Z5014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2261,Z6610,Z2261,Z2261⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7318,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z986 20),Z4380,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1852,(R (R Z5391 u90 90) u114 114),Z1852,Z1852⟩,⟨Z2507,(R Z6829 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z318 71),Z3750,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z4641,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1971,Z5725,Z1971,Z1971⟩,⟨(R (R Z2716 u84 84) u114 114),Z6926,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z499,(R Z3984 u76 76),Z499,Z499⟩,⟨(R Z1473 u61 61),(R Z4847 u76 76),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2151,(R Z6194 u28 28),Z2151,Z2151⟩,⟨Z2965,Z7141,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z723 7),Z4212,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5202 u90 90) u114 114),Z1724,Z1724⟩,⟨(R Z2294 u76 76),Z6717,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3337,Z7497,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3610,(R Z7737 u28 28),Z141⟩,⟨Z1060,Z4470,Z1060,Z1060⟩,⟨Z1868,Z5459,Z1868,Z1868⟩,⟨Z2623,Z6851,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z3782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z4687 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6999 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z599,(R Z4018 u76 76),Z599,Z599⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z4887 u76 76),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2188,(R Z6409 u28 28),Z2188,Z2188⟩,⟨(R u121 Z3048 121),Z7182,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z799 80),(R Z4260 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1760,(R Z5262 u114 114),Z1760,Z1760⟩,⟨(R Z2342 u125 125),Z6739,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,(R Z7522 u28 28),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R Z7527 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4271 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5271 u114 114),Z1765,Z1765⟩,⟨(R u126 Z2377 126),Z6744,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z163,Z3633,(R Z7746 u28 28),Z163⟩,⟨Z1077,Z4483,Z1077,Z1077⟩,⟨Z1876,Z5471,Z1876,Z1876⟩,⟨Z2637,Z6858,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z344 7),Z3789,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z4734 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),(R Z5838 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7027,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z620,(R Z4024 u76 76),Z620,Z620⟩,⟨(R Z1574 u32 32),Z4927,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2221 107),Z6426,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3092 u64 64),Z7209,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3445,Z7582,(R u65 Z22 65)⟩,⟨(R u20 Z879 20),(R Z4307 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1821,(R Z5322 u90 90),Z1821,Z1821⟩,⟨(R u107 Z2428 107),Z6766,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z247,Z3670,Z7808,Z247⟩,⟨Z1112,(R Z4530 u114 114),Z1112,Z1112⟩,⟨Z1927,(R Z5545 u114 114),Z1927,Z1927⟩,⟨Z2662,Z6880,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z4777 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨(R u56 Z2882 56),Z7089,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z652,Z4067,Z652,Z652⟩,⟨(R u96 Z1641 96),Z4969,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u107 Z2240 107),Z6530,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3202 126),Z7264,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7619,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4346 u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1837,(R Z5365 u90 90),Z1837,Z1837⟩,⟨(R u80 Z2487 80),(R Z6808 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z295,Z3715,Z295,Z295⟩,⟨(R u7 Z1139 7),Z4570,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨Z2680,Z6898,Z2680,Z2680⟩⟩,⟨⟨Z464,Z3884,Z464,Z464⟩,⟨Z1390,(R Z4806 u76 76),Z1390,Z1390⟩,⟨(R u57 Z2102 57),Z6118,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z7123,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z690 80),Z4114,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1692 65),(R Z5030 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2268,Z6642,Z2268,Z2268⟩,⟨Z3317,(R Z7356 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R Z7689 u28 28),(R u65 Z71 65)⟩,⟨Z1023,Z4391,Z1023,Z1023⟩,⟨Z1857,(R Z5401 u90 90),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6837,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3758,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z4651 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u117 Z2749 117),Z6965,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z519 u43 43),(R Z3994 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1487,(R Z4854 u76 76),Z1487,Z1487⟩,⟨Z2164,Z6354,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7149,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4228,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,(R Z5216 u114 114),Z1735,Z1735⟩,⟨(R (R Z2318 u46 46) u61 61),Z6724,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,Z7541,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4282 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),(R Z5286 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2386 126),Z6750,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3642,(R Z7753 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,(R Z4492 u114 114),Z1086,Z1086⟩,⟨(R Z1897 u53 53),(R Z5488 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2643,Z6864,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4739 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u71 Z2022 71),Z5957,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7041,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z629,(R Z4030 u76 76),Z629,Z629⟩,⟨(R u96 Z1584 96),(R Z4938 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2225 107),Z6442,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3105,Z7221,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4324,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1825,(R Z5333 u90 90),Z1825,Z1825⟩,⟨(R u107 Z2440 107),Z6773,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z268,Z3675,Z7823,Z268⟩,⟨Z1119,Z4535,Z1119,Z1119⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨Z2666,Z6885,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z4784 u76 76) u90 90),Z1372,Z1372⟩,⟨Z2069,Z6022,Z2069,Z2069⟩,⟨(R u56 Z2897 56),Z7096,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4079,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z4995,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2254,(R Z6550 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3206 126),Z7283,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,Z7628,(R u1 Z43 1)⟩,⟨(R u20 Z973 20),Z4352,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1845,(R Z5371 u90 90),Z1845,Z1845⟩,⟨Z2491,Z6813,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z302 7),Z3732,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z4584,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1961,(R Z5696 u114 114),Z1961,Z1961⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6907 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R Z488 u76 76),Z3927,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 Z1427 96),(R Z4816 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R Z7129 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z696,(R Z4191 u90 90),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5045 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2273 107),Z6682,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,Z7489,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,Z7699,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4400 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1861,Z5419,Z1861,Z1861⟩,⟨Z2582,(R Z6842 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z328 71),Z3762,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4666,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1986 7),(R Z5762 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2757 117),(R Z6982 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4004 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1497 u125 125),(R (R Z4862 u76 76) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2175,Z6374,Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4246,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z5233,Z1740,Z1740⟩,⟨Z2325,Z6729,Z2325,Z2325⟩,⟨Z3373,Z7513,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,Z7559,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z4287 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),(R Z5298 u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3649,(R Z7761 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1099,Z4506,Z1099,Z1099⟩,⟨(R u117 Z1903 117),(R Z5526 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z6868,Z2647,Z2647⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3832,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,(R (R Z4745 u76 76) u114 114),Z1341,Z1341⟩,⟨(R u56 Z2036 56),Z5974,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7055,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z638,Z4055,Z638,Z638⟩,⟨(R Z1605 u127 127),(R Z4945 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2232 107),(R Z6494 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3117,Z7244,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R Z7593 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),Z4331,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1829,(R Z5352 u90 90),Z1829,Z1829⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6796 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3690,Z7828,Z287⟩,⟨Z1125,Z4558,Z1125,Z1125⟩,⟨(R Z1948 u46 46),Z5653,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u20 Z2670 20),Z6890,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨Z1378,(R (R Z4789 u76 76) u90 90),Z1378,Z1378⟩,⟨Z2078,Z6046,Z2078,Z2078⟩,⟨(R (R u56 Z2904 56) u64 64),Z7100,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4091,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R Z5006 u114 114),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2258,(R Z6566 u28 28),Z2258,Z2258⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7309,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7637,(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z4374,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1849,(R Z5377 u90 90),Z1849,Z1849⟩,⟨(R u80 Z2499 80),Z6822,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R u7 Z314 7),Z3738,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z4628 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,(R Z5711 u114 114),Z1966,Z1966⟩,⟨(R (R Z2713 u114 114) u120 120),Z6918,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z3974 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4839 u76 76),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2126 121),Z6178,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z7133 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4200,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5198 u90 90),Z1712,Z1712⟩,⟨Z2280,Z6702,Z2280,Z2280⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,Z7728,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),Z4414,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1865,Z5452,Z1865,Z1865⟩,⟨Z2613,(R Z6846 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3776,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4675 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z561,(R Z4010 u76 76),Z561,Z561⟩,⟨(R u126 Z1535 126),(R Z4881 u76 76),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2185,Z6398,Z2185,Z2185⟩,⟨(R u57 Z3033 57),Z7165,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z788 80),(R Z4256 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1753,Z5256,Z1753,Z1753⟩,⟨Z2334,Z6735,Z2334,Z2334⟩,⟨Z3380,Z7517,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R Z7568 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4292 u90 90) u114 114),Z864,Z864⟩,⟨Z1814,(R Z5316 u90 90),Z1814,Z1814⟩,⟨(R u63 Z2404 63),Z6759,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3661,Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z4516,Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z5536 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z6876,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,(R Z4769 u76 76),Z1359,Z1359⟩,⟨(R u56 Z2044 56),(R Z5990 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2864 117),Z7084,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z647,(R Z4060 u90 90),Z647,Z647⟩,⟨(R u96 Z1637 96),Z4956,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u107 Z2236 107),Z6510,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3123,(R Z7252 u28 28),Z3123,Z3123⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7599,Z35⟩,⟨Z956,Z4340,Z956,Z956⟩,⟨Z1833,(R (R Z5357 u90 90) u114 114),Z1833,Z1833⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6801,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨Z1129,Z4563,Z1129,Z1129⟩,⟨Z1952,Z5665,Z1952,Z1952⟩,⟨(R u20 Z2675 20),Z6894,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z456,Z3880,Z456,Z456⟩,⟨Z1385,(R (R Z4794 u76 76) u90 90),Z1385,Z1385⟩,⟨(R Z2082 u120 120),Z6074,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2945 57),Z7104,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z685,(R Z4098 u114 114),Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z5015 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2262,Z6614,Z2262,Z2262⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7648 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z989 20),Z4382,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1853,(R Z5392 u90 90),Z1853,Z1853⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3752,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z4642,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1972,(R Z5726 u114 114),Z1972,Z1972⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z514,(R (R Z3986 u76 76) u90 90),Z514,Z514⟩,⟨Z1476,(R Z4849 u76 76),Z1476,Z1476⟩,⟨(R Z2157 u46 46),Z6214,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7145,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5206 u90 90),Z1726,Z1726⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3339,Z7499,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3611,(R Z7741 u28 28),(R u20 Z155 20)⟩,⟨(R u117 Z1064 117),Z4472,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1869,Z5465,Z1869,Z1869⟩,⟨Z2629,Z6852,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3783,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R Z4688 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2007 71),(R Z5817 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7001,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z602,(R Z4019 u76 76),Z602,Z602⟩,⟨(R u126 Z1546 126),(R (R Z4889 u76 76) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2216 107),(R Z6410 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7202,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4266 u90 90),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1761 u114 114),Z5263,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2344 u125 125),Z6740,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z7523 u28 28),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R Z7528 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4274 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),Z5272,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2380 126),Z6745,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3635,(R Z7749 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z4486,Z1079,Z1079⟩,⟨Z1893,Z5481,Z1893,Z1893⟩,⟨Z2638,Z6859,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z361 71),Z3823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R Z4735 u76 76) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),(R Z5841 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2789 62),Z7037,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z621,(R (R Z4026 u76 76) u114 114),Z621,Z621⟩,⟨(R u96 Z1580 96),(R Z4931 u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u107 Z2222 107),Z6430,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7213,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3446,Z7584,(R u65 Z23 65)⟩,⟨Z882,(R Z4308 u90 90),Z882,Z882⟩,⟨Z1822,(R Z5325 u90 90),Z1822,Z1822⟩,⟨(R u107 Z2432 107),Z6768,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z263,Z3671,Z7810,Z263⟩,⟨Z1114,(R Z4531 u114 114),Z1114,Z1114⟩,⟨Z1928,Z5546,Z1928,Z1928⟩,⟨Z2663,Z6881,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R (R Z4778 u76 76) u114 114),Z1368,Z1368⟩,⟨Z2057,Z6010,Z2057,Z2057⟩,⟨(R u56 Z2884 56),Z7090,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z657,Z4068,Z657,Z657⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z4973 u114 114),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u107 Z2241 107),(R Z6534 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3203 126),Z7266,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7620,(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z4347 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1838,(R Z5366 u90 90),Z1838,Z1838⟩,⟨Z2488,Z6809,Z2488,Z2488⟩⟩,⟨⟨Z296,Z3725,Z296,Z296⟩,⟨(R u7 Z1141 7),Z4571,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R Z5687 u114 114),Z1957,Z1957⟩,⟨(R u20 Z2681 20),Z6899,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,⟨Z1391,(R (R Z4807 u76 76) u114 114),Z1391,Z1391⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6122,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2951 121),Z7124,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4115,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1694 65),Z5034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2269 107),Z6646,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3319,(R Z7357 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R Z7691 u28 28),Z87⟩,⟨Z1025,Z4394,Z1025,Z1025⟩,⟨Z1858,(R (R Z5403 u90 90) u114 114),Z1858,Z1858⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6839 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3759,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R Z4652 u114 114),Z1177,Z1177⟩,⟨Z1977,(R Z5738 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6969,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u107 Z532 107),(R Z3995 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1490,(R Z4857 u76 76),Z1490,Z1490⟩,⟨Z2166,Z6358,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7150,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4230 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,Z5220,Z1736,Z1736⟩,⟨(R (R Z2319 u46 46) u61 61),Z6725,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7507,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3424,Z7544,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z4283 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5290,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2388 126),Z6751,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3644,(R Z7754 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,Z4494,Z1088,Z1088⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨Z2644,Z6865,Z2644,Z2644⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3829,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4740 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7042,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z631,(R Z4031 u76 76),Z631,Z631⟩,⟨(R u96 Z1585 96),(R Z4940 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2226 107),Z6446,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3106,Z7223,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4326,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1826,(R (R Z5334 u90 90) u114 114),Z1826,Z1826⟩,⟨(R Z2451 u127 127),Z6777,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z269,Z3677,Z7824,Z269⟩,⟨Z1121,Z4546,Z1121,Z1121⟩,⟨Z1943,(R Z5566 u114 114),Z1943,Z1943⟩,⟨(R u56 Z2667 56),Z6887,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z4785 u76 76) u90 90),Z1373,Z1373⟩,⟨Z2071,Z6026,Z2071,Z2071⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7097 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4082,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z4996 u114 114),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2255,(R Z6554 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3207 126),Z7285,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,Z7629,(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z4362,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1846,(R Z5374 u90 90),Z1846,Z1846⟩,⟨(R u80 Z2493 80),Z6814,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u7 Z303 7),Z3733,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),Z4623,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6909,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z3931,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z4820 u76 76) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6158,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z703,(R Z4192 u90 90),Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5193 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2274 107),Z6686,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3323,Z7490,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,Z7707,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u53 53),Z4402,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1862,Z5420,Z1862,Z1862⟩,⟨Z2584,(R Z6843 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u71 Z329 71),Z3763,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4667,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2758 117),Z6986,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z548,(R Z4006 u76 76),Z548,Z548⟩,⟨(R Z1498 u125 125),(R Z4863 u76 76),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z7156,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4247,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5248,Z1743,Z1743⟩,⟨Z2328,Z6731,Z2328,Z2328⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,Z7562,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4288 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1802 107),(R Z5301 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2394 126),Z6756,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3651,(R Z7764 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),Z4508,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1905 117),Z5530,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z6869,Z2648,Z2648⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3833,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1352,(R Z4746 u76 76),Z1352,Z1352⟩,⟨(R u56 Z2038 56),Z5978,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2831 56),Z7057,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z641,Z4056,Z641,Z641⟩,⟨(R u96 Z1633 96),(R (R Z4946 u90 90) u114 114),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u107 Z2233 107),Z6498,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3118,(R Z7249 u28 28),Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),Z4332,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1830,(R Z5353 u90 90),Z1830,Z1830⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6797,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3691,Z7833,Z288⟩,⟨Z1126,Z4559,Z1126,Z1126⟩,⟨(R Z1949 u46 46),Z5656,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2671 56),(R Z6891 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨Z1379,(R (R Z4791 u76 76) u90 90),Z1379,Z1379⟩,⟨(R Z2079 u120 120),Z6050,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2939 57),Z7101,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4092,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u96 Z1654 96),Z5010,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2259,Z6582,Z2259,Z2259⟩,⟨(R u63 Z3231 63),(R Z7310 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,Z7638,(R u65 Z64 65)⟩,⟨(R u20 Z982 20),Z4376,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1850,(R Z5380 u90 90),Z1850,Z1850⟩,⟨(R u80 Z2500 80),Z6823,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 Z315 7),Z3739,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z4630,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6920,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z493,(R Z3975 u76 76),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4842 u76 76),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2128 121),Z6182,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z7138,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4208,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R Z5200 u90 90),Z1720,Z1720⟩,⟨Z2282,Z6710,Z2282,Z2282⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,Z7729,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),Z4415,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1866,Z5457,Z1866,Z1866⟩,⟨Z2619,Z6849,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z3778,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z4676 u114 114),Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R Z5774 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4011 u76 76),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u126 Z1536 126),(R (R Z4883 u76 76) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2186,Z6402,Z2186,Z2186⟩,⟨(R u121 Z3046 121),Z7168,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4258 u90 90),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1756,Z5258,Z1756,Z1756⟩,⟨Z2336,Z6737,Z2336,Z2336⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7572,(R u65 Z19 65)⟩,⟨(R u20 Z866 20),(R Z4294 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1818,(R Z5317 u90 90),Z1818,Z1818⟩,⟨(R u63 Z2411 63),Z6760,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3663,Z7800,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z4523,Z1105,Z1105⟩,⟨Z1919,Z5537,Z1919,Z1919⟩,⟨Z2659,Z6877,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R Z4772 u76 76),Z1361,Z1361⟩,⟨(R u56 Z2047 56),Z5994,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7085 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z649,Z4062,Z649,Z649⟩,⟨(R u96 (R u80 Z1638 80) 96),Z4958,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u107 Z2237 107),Z6514,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7253 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3509,Z7607,(R u1 Z36 1)⟩,⟨Z961,Z4342,Z961,Z961⟩,⟨Z1834,(R Z5358 u90 90),Z1834,Z1834⟩,⟨Z2482,Z6802,Z2482,Z2482⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨(R u7 Z1132 7),Z4564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,(R Z5666 u114 114),Z1953,Z1953⟩,⟨(R u56 Z2677 56),Z6895,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1386,(R (R Z4797 u76 76) u90 90),Z1386,Z1386⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7105,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z686,(R Z4099 u114 114),Z686,Z686⟩,⟨(R u1 Z1674 1),Z5016,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2264 u43 43),Z6622,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3302 126),Z7326,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R Z7650 u28 28),(R u65 Z68 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4383,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1854,(R Z5395 u90 90),Z1854,Z1854⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3754,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z4643,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1973,Z5730,Z1973,Z1973⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6955,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z3988 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1479,(R Z4851 u76 76),Z1479,Z1479⟩,⟨(R Z2159 u46 46),Z6226,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7146,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4224,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1729,Z5208,Z1729,Z1729⟩,⟨Z2310,Z6720,Z2310,Z2310⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3613,(R Z7742 u28 28),(R u20 Z158 20)⟩,⟨(R u117 Z1067 117),Z4474,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1870,Z5466,Z1870,Z1870⟩,⟨Z2632,Z6854,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3784,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z4702,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2010 71),Z5821,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,Z7003,Z2772,Z2772⟩⟩,⟨⟨Z609,(R Z4020 u76 76),Z609,Z609⟩,⟨Z1553,(R (R Z4892 u76 76) u114 114),Z1553,Z1553⟩,⟨(R u107 Z2217 107),Z6414,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3059 121),Z7203,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4267 u90 90),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1762 u114 114),Z5266,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2345 u125 125),Z6741,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,(R Z7524 u28 28),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R Z7529 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4275 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5275,Z1788,Z1788⟩,⟨(R u126 Z2382 126),Z6746,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3637,(R Z7750 u28 28),(R Z189 u76 76)⟩,⟨Z1082,(R Z4490 u114 114),Z1082,Z1082⟩,⟨(R Z1894 u53 53),(R Z5482 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2640,Z6860,Z2640,Z2640⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3826,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),(R Z4736 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),(R Z5855 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),Z7039,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z625,(R (R Z4027 u76 76) u114 114),Z625,Z625⟩,⟨(R u96 Z1581 96),Z4935,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u107 Z2223 107),Z6434,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3447,Z7586,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4316,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5328 u90 90),Z1823,Z1823⟩,⟨(R u107 Z2434 107),(R Z6769 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z266,Z3672,Z7812,Z266⟩,⟨Z1115,(R Z4532 u114 114),Z1115,Z1115⟩,⟨Z1931,Z5549,Z1931,Z1931⟩,⟨Z2664,Z6883,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z422 65),Z3864,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z4779 u76 76),Z1369,Z1369⟩,⟨Z2061,Z6014,Z2061,Z2061⟩,⟨(R u56 Z2885 56),Z7091,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4075,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u96 Z1643 96),Z4974,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2242,(R Z6538 u28 28),Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7267,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7623,(R u1 Z41 1)⟩,⟨Z969,(R Z4348 u114 114),Z969,Z969⟩,⟨Z1839,(R (R Z5367 u90 90) u114 114),Z1839,Z1839⟩,⟨(R u80 Z2489 80),Z6811,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z297,Z3727,Z297,Z297⟩,⟨(R u7 Z1143 7),Z4582,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1959,Z5691,Z1959,Z1959⟩,⟨(R u20 Z2682 20),Z6900,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z484,(R Z3895 u76 76),Z484,Z484⟩,⟨Z1392,(R Z4808 u76 76),Z1392,Z1392⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z7126,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4116,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R Z5036 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2270 107),Z6650,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3320,(R Z7358 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7693 u28 28),Z88⟩,⟨Z1028,Z4396,Z1028,Z1028⟩,⟨Z1859,(R (R Z5406 u90 90) u114 114),Z1859,Z1859⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z326 71),Z3760,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z4654,Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R Z5741 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2752 117),(R Z6972 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u107 Z535 107),(R Z3996 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1495 u125 125),(R Z4860 u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2171,(R Z6362 u28 28),Z2171,Z2171⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z745 71),(R Z4231 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,Z5224,Z1738,Z1738⟩,⟨(R (R Z2320 u46 46) u61 61),Z6726,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7547,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4284 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),(R Z5292 u114 114),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2390 126),Z6753,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3645,(R Z7755 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1095,Z4495,Z1095,Z1095⟩,⟨(R u117 Z1900 117),(R Z5494 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,Z6866,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R Z4743 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R u126 Z2818 126),(R Z7043 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z632,(R Z4042 u76 76),Z632,Z632⟩,⟨Z1590,(R Z4942 u90 90),Z1590,Z1590⟩,⟨(R u107 Z2228 107),Z6450,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3107,(R Z7238 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4328,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1827,(R Z5335 u90 90),Z1827,Z1827⟩,⟨Z2454,Z6793,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3679,Z7825,Z270⟩,⟨Z1123,Z4547,Z1123,Z1123⟩,⟨(R Z1945 u46 46),(R Z5572 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z4787 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2074,Z6029,Z2074,Z2074⟩,⟨(R (R u56 Z2900 56) u64 64),Z7098,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4083,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1650 96),Z5000,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2256,(R Z6558 u28 28),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z7307,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R Z7633 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),Z4363,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1847,(R Z5375 u90 90),Z1847,Z1847⟩,⟨(R u80 Z2495 80),Z6816,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4624,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,Z5709,Z1963,Z1963⟩,⟨(R u20 Z2686 20),Z6911,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z3947,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1447,(R Z4824 u76 76),Z1447,Z1447⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6162,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),(R Z7131 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,Z4196,Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5196 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2276 107),Z6694,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3324,(R Z7491 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,Z7717,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),Z4403,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1863,(R Z5425 u114 114),Z1863,Z1863⟩,⟨Z2585,(R Z6844 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z330 71),Z3764,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1210 96),Z4668,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1990 7),(R Z5768 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2761 117),Z6988,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z550,(R Z4007 u76 76),Z550,Z550⟩,⟨(R Z1499 u125 125),(R Z4866 u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7158,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4248,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z5251,Z1749,Z1749⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,Z7563,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4290 u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5305,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2396,Z6757,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3654,(R Z7765 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z4514,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),Z5532,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2649,Z6872,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R Z4749 u76 76),Z1355,Z1355⟩,⟨Z2041,Z5982,Z2041,Z2041⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7058 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z644,(R Z4058 u90 90),Z644,Z644⟩,⟨(R u96 Z1634 96),(R Z4947 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u107 Z2234 107),Z6502,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3119,(R Z7250 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R Z7595 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),Z4338,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,(R Z5355 u90 90),Z1831,Z1831⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6799,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3696,Z7844,Z289⟩,⟨Z1127,Z4560,Z1127,Z1127⟩,⟨(R Z1950 u46 46),(R Z5657 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2672 56),Z6892,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z452,Z3878,Z452,Z452⟩,⟨Z1381,(R (R Z4792 u76 76) u90 90),Z1381,Z1381⟩,⟨(R Z2080 u120 120),Z6054,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),Z7102,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 Z682 80),Z4095,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u1 Z1663 1),Z5013,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2260,Z6602,Z2260,Z2260⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7314,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,Z7639,(R u65 Z65 65)⟩,⟨(R u20 Z983 20),Z4379,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1851,(R Z5390 u90 90),Z1851,Z1851⟩,⟨Z2501,Z6825,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z317 7),Z3741,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z4631,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6922 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z496,(R Z3976 u76 76),Z496,Z496⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4843 u76 76) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2136,Z6190,Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u125 125),Z7139,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4211,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z5201 u90 90),Z1723,Z1723⟩,⟨Z2285,Z6713,Z2285,Z2285⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3608,(R Z7735 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),Z4416,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1867,(R Z5458 u114 114),Z1867,Z1867⟩,⟨Z2620,Z6850,Z2620,Z2620⟩⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z4686 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R Z5777 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6996 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4012 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z4884 u76 76),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2187,Z6406,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7178 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4259 u90 90),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1759 u114 114),Z5261,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2339,(R Z6738 u28 28),Z2339,Z2339⟩,⟨Z3384,Z7520,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R Z7578 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z875 20),(R Z4295 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,(R Z5320 u90 90),Z1819,Z1819⟩,⟨(R u63 Z2415 63),Z6762,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3665,Z7801,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z4524,Z1106,Z1106⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨Z2660,Z6878,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z4773 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2048,Z5998,Z2048,Z2048⟩,⟨(R u56 Z2879 56),Z7086,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z650,Z4064,Z650,Z650⟩,⟨(R u96 Z1639 96),(R Z4960 u114 114),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u107 Z2238 107),Z6518,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3200 126),Z7258,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z7613,(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z4343,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1835,(R Z5361 u90 90),Z1835,Z1835⟩,⟨(R u80 Z2484 80),Z6804,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z293,Z3712,Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z4567 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z5670,Z1954,Z1954⟩,⟨(R u56 Z2678 56),Z6896,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z461,Z3882,Z461,Z461⟩,⟨Z1388,(R Z4803 u76 76),Z1388,Z1388⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,(R Z4100 u114 114),Z687,Z687⟩,⟨(R u1 Z1675 1),Z5019,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2266 u43 43),Z6626,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7333 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,Z7654,(R u65 Z69 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4384,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1855,(R (R Z5397 u90 90) u114 114),Z1855,Z1855⟩,⟨(R u121 Z2547 121),Z6834,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3756,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z4644,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,(R Z5732 u114 114),Z1974,Z1974⟩,⟨(R u117 Z2746 117),Z6960,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z517 u43 43),(R Z3990 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1481,(R Z4852 u76 76),Z1481,Z1481⟩,⟨(R Z2161 u46 46),(R Z6254 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7147,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4226,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1732,Z5211,Z1732,Z1732⟩,⟨Z2313,(R Z6721 u28 28),Z2313,Z2313⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3620,(R Z7743 u28 28),(R u20 Z160 20)⟩,⟨Z1070,Z4475,Z1070,Z1070⟩,⟨Z1871,(R Z5467 u114 114),Z1871,Z1871⟩,⟨Z2634,Z6856,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z4703,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2012 71),(R Z5823 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7012,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z615,(R Z4022 u76 76),Z615,Z615⟩,⟨(R u63 Z1566 63),(R Z4896 u76 76),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u107 Z2219 107),Z6418,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7204,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4268 u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1763 u114 114),Z5269,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2346 u125 125),Z6742,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z7525 u28 28),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38929 ok38929)
