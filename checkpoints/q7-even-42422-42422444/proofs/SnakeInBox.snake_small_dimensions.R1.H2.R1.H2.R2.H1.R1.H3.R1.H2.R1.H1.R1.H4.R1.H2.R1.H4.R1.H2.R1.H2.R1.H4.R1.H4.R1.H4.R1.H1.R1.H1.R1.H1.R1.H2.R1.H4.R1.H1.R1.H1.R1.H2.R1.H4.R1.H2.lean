import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s17393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116998268758048832) (lf 155653) (lf 155653)) (node (lf 94569476931722) (lf 972854492306014220) (lf 94569476931722) (lf 94569476931722)) (lf 6241820749) (lf 119856096297000)) (node (node (lf 614411) (lf 1117012562409242714) (lf 614411) (lf 614411)) (node (lf 106115691389089) (lf 107764488208452) (lf 106115691389089) (lf 106115691389089)) (lf 57731139051561) (lf 1026937272333533268)) (node (node (lf 10134659209) (lf 1103472078994309146) (lf 10134659209) (lf 10134659209)) (lf 48933166948361) (lf 3162383) (lf 1026937269984591912)) (node (node (lf 14966579355) (lf 675614716265152520) (lf 14966579355) (lf 14966579355)) (lf 48933972369429) (lf 3244369) (lf 1026915280154820652))) (node (node (node (lf 1335431) (lf 981894677043822664) (lf 1335431) (lf 1335431)) (node (lf 1417361) (lf 972878684917268506) (lf 1417361) (lf 1417361)) (lf 1843423) (lf 1008900883591462956)) (node (node (lf 647185) (lf 1103472077786349576) (lf 647185) (lf 647185)) (node (lf 15235342531) (lf 108858631127110) (lf 15235342531) (lf 15235342531)) (lf 2007251) (lf 1117015861950873696)) (node (node (lf 14563942537) (lf 1103475378200330276) (lf 14563942537) (lf 14563942537)) (lf 58829174317131) (lf 3244315) (lf 136347495743528)) (node (node (lf 15101075617) (lf 6272640657369000624136) (lf 15101075617) (lf 15101075617)) (lf 14967054487) (lf 3244383) (lf 918834386387435574))) (node (node (node (lf 4630814725) (lf 954875278302806092) (lf 4630814725) (lf 4630814725)) (node (lf 855785096552530086) (lf 891802893152731172) (lf 855785096552530086) (lf 855785096552530086)) (lf 1013431976714764448) (lf 900825487650652224)) (node (node (lf 5436088337) (lf 134702523580428) (lf 5436088337) (lf 5436088337)) (lf 125908377215173) (lf 206716307161176) (lf 94564845453352)) (node (node (lf 10805797005) (lf 1103500667370799146) (lf 10805797005) (lf 10805797005)) (lf 100344827939109294114947140) (lf 3375413) (lf 8412580083304722071596)) (node (node (lf 3020234789) (lf 101164197216264) (lf 3020234789) (lf 3020234789)) (lf 1549304248486494280) (lf 3506539) (lf 1026920777444524086))) (node (node (node (lf 1122439) (lf 8412697198885266473044) (lf 1122439) (lf 1122439)) (node (lf 1548461) (lf 909818391173873702) (lf 1548461) (lf 1548461)) (lf 125909316706469) (lf 1117002668079775816)) (node (node (lf 1220755) (lf 134700107169812) (lf 1220755) (lf 1220755)) (lf 109964519030918) (lf 3318163) (lf 918844280247222312)) (node (node (lf 1302559) (lf 1103500669249847366) (lf 1302559) (lf 1302559)) (lf 101553310987325458780586000) (lf 3506497) (lf 9150503889449974857772)) (node (node (lf 88859811120685952352403462) (lf 972852292208951304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 51133398212635) (lf 3391869) (lf 8043735284817523802176)))) (node (node (node (node (lf 548875) (lf 8412634141893413404744) (lf 548875) (lf 548875)) (node (lf 1351139264859291684) (lf 81370840432660) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 1810651) (lf 9060532264)) (node (node (lf 1663115) (lf 123152416686176) (lf 1663115) (lf 1663115)) (node (lf 869299194305118368) (lf 111063023288394) (lf 869299194305118368) (lf 869299194305118368)) (lf 1630362445917274154) (lf 1117009264881107028)) (node (node (lf 12416458903) (lf 1103486372645683226) (lf 12416458903) (lf 12416458903)) (lf 57729796874249) (lf 3195157) (lf 1008926169741606952)) (node (node (lf 1318945) (lf 828747002958528520) (lf 1318945) (lf 1318945)) (lf 12544200349672429731908) (lf 3391829) (lf 7822284278442500816950))) (node (node (node (lf 1597579) (lf 1008916274808094792) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 747685504442744864) (lf 12282388627) (lf 12282388627)) (lf 14967070879) (lf 1116987274916986924)) (node (node (lf 1187979) (lf 1103486371437723656) (lf 1187979) (lf 1187979)) (node (lf 46734412161093) (lf 118754235842640) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 1117018060974129252)) (node (node (lf 972865490509791368) (lf 1103490771363348516) (lf 972865490509791368) (lf 972865490509791368)) (lf 120410282221763) (lf 3211553) (lf 7822239236948668891180)) (node (node (lf 2617548835) (lf 7305658325498614562824) (lf 2617548835) (lf 2617548835)) (lf 14966907031) (lf 3490145) (lf 8265096208204882935862))) (node (node (node (lf 13221568645) (lf 981896876067078220) (lf 13221568645) (lf 13221568645)) (node (lf 855784546461073558) (lf 7453250308979743342630) (lf 855784546461073558) (lf 855784546461073558)) (lf 1859683) (lf 105562445234240)) (node (node (lf 1187977) (lf 134699570298892) (lf 1187977) (lf 1187977)) (lf 125908377182341) (lf 136905573990584) (lf 918834384642424872)) (node (node (lf 12684894357) (lf 134703463465030) (lf 12684894357) (lf 12684894357)) (lf 112713499443340) (lf 3506485) (lf 7822320301741961707564)) (node (node (lf 6778363941) (lf 855758702970912776) (lf 6778363941) (lf 6778363941)) (lf 1777877) (lf 3391859) (lf 1116992771199909942))) (node (node (node (lf 1122313) (lf 1008922871877861460) (lf 1122313) (lf 1122313)) (node (lf 4228309039) (lf 891813892698193962) (lf 4228309039) (lf 4228309039)) (lf 134155788124324) (lf 981896878281670732)) (node (node (lf 10256632915856606773254) (lf 1103469879702585366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729259987013) (lf 3383707) (lf 1026930672914726952)) (node (node (lf 6375612447) (lf 16442523728) (lf 6375612447) (lf 6375612447)) (lf 12396644407632368042000) (lf 3260741) (lf 954857685848326188)) (node (node (lf 22542605918217) (lf 999873891047030792) (lf 22542605918217) (lf 22542605918217)) (lf 122610245001371) (lf 3506557) (lf 9150539929242110165056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043735289215570313288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234445) (lf 101165136936982) (lf 11611234445) (lf 11611234445)) (lf 14832804045) (lf 136348502523944)) (node (node (lf 9887797121270128132100) (lf 1117018059967348836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 5570601027) (lf 891817186803892286) (lf 5570601027) (lf 5570601027)) (lf 7315742765) (lf 119856096395354)) (node (node (lf 14564139159) (lf 1103473178908606496) (lf 14564139159) (lf 14564139159)) (lf 119310502125705) (lf 3162391) (lf 1026943867054456872)) (node (node (lf 1319071) (lf 828750301493461000) (lf 1319071) (lf 1319071)) (lf 121510599237829) (lf 3539285) (lf 8265042165009354391606))) (node (node (node (lf 7158066364012550996100) (lf 9150611991234194735176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 20669825044) (lf 972865487422292000) (lf 20669825044) (lf 20669825044)) (lf 53332690018337) (lf 954863185889493046)) (node (node (lf 1302663) (lf 1103500665089097736) (lf 1302663) (lf 1302663)) (lf 46734412128261) (lf 2007253) (lf 136348770959462)) (node (node (lf 972878685320413320) (lf 1103503965503078436) (lf 972878685320413320) (lf 972878685320413320)) (lf 119860392116362) (lf 3195173) (lf 819749697026965548)) (node (node (lf 12013838499) (lf 8191102041038283653128) (lf 12013838499) (lf 12013838499)) (lf 122060287819926) (lf 3457381) (lf 9150539923744552026166))) (node (node (node (lf 11074183301) (lf 1008918473831350348) (lf 11074183301) (lf 11074183301)) (node (lf 16711688377) (lf 909828290939273254) (lf 16711688377) (lf 16711688377)) (lf 15369789635) (lf 954873081225707592)) (node (node (lf 5570207763) (lf 1103464382010146836) (lf 5570207763) (lf 5570207763)) (lf 8412670170696942895236) (lf 2007229) (lf 100062672109608)) (node (node (lf 12684796045) (lf 134705074077790) (lf 12684796045) (lf 12684796045)) (lf 5436465227) (lf 3522871) (lf 900814490319781932)) (node (node (lf 94569074278532) (lf 882780300735184904) (lf 94569074278532) (lf 94569074278532)) (lf 16711885001) (lf 3408249) (lf 900825485704495168))) (node (node (node (lf 9740205152082650513412) (lf 9150611997831264501844) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819292319) (lf 7453340383171314171946) (lf 12819292319) (lf 12819292319)) (lf 66527500755045) (lf 112159515000908)) (node (node (lf 10256632915856606773254) (lf 134702523662358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 44535120453641) (lf 3260681) (lf 954875276826345512)) (node (node (lf 4228112407) (lf 630578719991365640) (lf 4228112407) (lf 4228112407)) (lf 1745107) (lf 3227975) (lf 8412697176895033917484)) (node (node (lf 1333122667058085924) (lf 855785093665898508) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 990912328639266970) (lf 123154362793995) (lf 9150566950839874437184)))) (node (node (node (node (lf 1335429) (lf 9150539933640156676168) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 972859989864153110) (lf 4228243499) (lf 4228243499)) (lf 12913153249393756454942) (lf 918828891312324652)) (node (node (lf 13758472325) (lf 1103463281693196296) (lf 13758472325) (lf 13758472325)) (node (lf 14161584323) (lf 891820485338775620) (lf 14161584323) (lf 14161584323)) (lf 974947) (lf 1026943869671735392)) (node (node (lf 12416360585) (lf 134700912476192) (lf 12416360585) (lf 12416360585)) (lf 972888033719779464) (lf 3293463) (lf 125351171489832)) (node (node (lf 1581217) (lf 6272631650169745866760) (lf 1581217) (lf 1581217)) (lf 9003002018649834406036) (lf 3359067) (lf 7822338321638029361206))) (node (node (node (lf 4630585349) (lf 8043735291414593568844) (lf 4630585349) (lf 4630585349)) (node (lf 1396180759362191382) (lf 828755800930730020) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 12986944728738600517664) (lf 1008906381418037302)) (node (node (lf 2214731789) (lf 1103464381473275916) (lf 2214731789) (lf 2214731789)) (lf 125907840311491) (lf 2039929) (lf 900814488306286632)) (node (node (lf 14698143899) (lf 1103500667102363686) (lf 14698143899) (lf 14698143899)) (lf 59928551710789) (lf 3309863) (lf 7527136367765052981292)) (node (node (lf 15235080355) (lf 855785093397463048) (lf 15235080355) (lf 15235080355)) (lf 66526963769429) (lf 3359083) (lf 8412724203990356328502))) (node (node (node (lf 73735) (lf 9150611993433217990732) (lf 73735) (lf 73735)) (node (lf 21072691226) (lf 101166210678822) (lf 21072691226) (lf 21072691226)) (lf 13134568226422340206660) (lf 1026930675263766600)) (node (node (lf 12013723795) (lf 1103473178103300116) (lf 12013723795) (lf 12013723795)) (lf 12027628456416746422278) (lf 1818814) (lf 1026926274868150312)) (node (node (lf 990895282853200020) (lf 134703328395332) (lf 990895282853200020) (lf 990895282853200020)) (lf 6375989323) (lf 3350935) (lf 8043699245025388494892)) (node (node (lf 56628540153895) (lf 8191246156226359771144) (lf 56628540153895) (lf 56628540153895)) (lf 14564368585) (lf 3539321) (lf 8265060184905422045248))) (node (node (node (lf 1138699) (lf 8412724223781565628506) (lf 1138699) (lf 1138699)) (node (lf 175926223028256) (lf 909831590682116158) (lf 175926223028256) (lf 175926223028256)) (lf 66527500754985) (lf 981901276059746388)) (node (node (lf 1499287) (lf 1103500666028621846) (lf 1499287) (lf 1499287)) (lf 48933703852101) (lf 3195149) (lf 112157300195368)) (node (node (lf 12819112095) (lf 666607518621007880) (lf 12819112095) (lf 12819112095)) (lf 1728659) (lf 3195211) (lf 1008900881376870444)) (node (node (lf 7181017131) (lf 101164465848332) (lf 7181017131) (lf 7181017131)) (lf 6241869909) (lf 109960491499560) (lf 1026926275002662976))))) (node (node (node (node (node (lf 286725) (lf 1116998268758081600) (lf 286725) (lf 286725)) (node (lf 11476942986) (lf 828753600833699860) (lf 11476942986) (lf 11476942986)) (lf 15101305051) (lf 123154362794024)) (node (node (lf 1155211) (lf 1026943867188707424) (lf 1155211) (lf 1155211)) (node (lf 12953575585) (lf 108863999836230) (lf 12953575585) (lf 12953575585)) (lf 66527500509225) (lf 116557293076564)) (node (node (lf 12416376981) (lf 1103473178505953306) (lf 12416376981) (lf 12416376981)) (lf 57729259970569) (lf 3244303) (lf 116555078336552)) (node (node (lf 12819095703) (lf 675614717875765256) (lf 12819095703) (lf 12819095703)) (lf 51132995625029) (lf 3260753) (lf 9150611975841031946284))) (node (node (node (lf 1597575) (lf 9150566955237920948296) (lf 1597575) (lf 1597575)) (node (lf 1581201) (lf 101165405372442) (lf 1581201) (lf 1581201)) (lf 15101321375) (lf 1008900883859898412)) (node (node (lf 385055) (lf 1103473177297993736) (lf 385055) (lf 385055)) (node (lf 15235375299) (lf 972886378143219782) (lf 15235375299) (lf 15235375299)) (lf 2007219) (lf 1117015862219309152)) (node (node (lf 14564139169) (lf 134702523777060) (lf 14564139169) (lf 14564139169)) (lf 58829979623499) (lf 3277083) (lf 136347495776296)) (node (node (lf 15100813457) (lf 828753600028393480) (lf 15100813457) (lf 15100813457)) (lf 14564253847) (lf 3318163) (lf 918834386655871030))) (node (node (node (lf 9463472261) (lf 9150539935839179931724) (lf 9463472261) (lf 9463472261)) (node (lf 855785096552530070) (lf 90166933454884) (lf 855785096552530070) (lf 855785096552530070)) (lf 123709958095008) (lf 954868683447631936)) (node (node (lf 9731940489) (lf 1103486371706159116) (lf 9731940489) (lf 9731940489)) (lf 125907571875973) (lf 206716307046488) (lf 94565113888808)) (node (node (lf 10403094669) (lf 134701583761450) (lf 10403094669) (lf 10403094669)) (lf 112713566560397) (lf 3391797) (lf 864785693300752428)) (node (node (lf 55528357437477) (lf 999900281473581064) (lf 55528357437477) (lf 55528357437477)) (lf 15101272277) (lf 3285391) (lf 1026920777712959542))) (node (node (node (lf 1237127) (lf 9150566961834990714964) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 91266445082662) (lf 1564735) (lf 1564735)) (lf 134155788370116) (lf 954875280248963148)) (node (node (lf 1745045) (lf 1103500665894404116) (lf 1745045) (lf 1745045)) (lf 1646665) (lf 3326211) (lf 954873077803057192)) (node (node (lf 2214846491) (lf 134703462809670) (lf 2214846491) (lf 2214846491)) (lf 12396576851988690042896) (lf 3522881) (lf 8043735273822407524396)) (node (node (lf 11208507526) (lf 74773770665992) (lf 11208507526) (lf 11208507526)) (lf 52232909840411) (lf 3416479) (lf 8265096213702441074752)))) (node (node (node (node (lf 286739) (lf 918844281992085576) (lf 286739) (lf 286739)) (node (lf 1351139264859242508) (lf 972858890352525332) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 15101305045) (lf 9328967720)) (node (node (lf 9887652990688889487364) (lf 1117015860944093280) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1597507) (lf 12348883024) (lf 1597507) (lf 1597507)) (lf 13355929156955920744490) (lf 1117009265149542484)) (node (node (lf 14563942551) (lf 1103500666297057306) (lf 14563942551) (lf 14563942551)) (lf 57730333745161) (lf 3227925) (lf 1026940568519524392)) (node (node (lf 1297071879269629968) (lf 7305604282303086018568) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 12544200349672429731860) (lf 3424597) (lf 8412580088802280210486))) (node (node (node (lf 1335443) (lf 9150593976835685220424) (lf 1335443) (lf 1335443)) (node (lf 100067571941522) (lf 891800692518862880) (lf 100067571941522) (lf 100067571941522)) (lf 1826975) (lf 900819990092513334)) (node (node (lf 1187975) (lf 1103489669972656136) (lf 1187975) (lf 1187975)) (node (lf 55530505183301) (lf 122052770775120) (lf 55530505183301) (lf 55530505183301)) (lf 134155586912434) (lf 1117018061242564708)) (node (node (lf 972878685320429716) (lf 1103492970386636836) (lf 972878685320429716) (lf 972878685320429716)) (lf 981896882577490058) (lf 3244321) (lf 8043600165833586163756)) (node (node (lf 2885984291) (lf 7453232278088559411208) (lf 2885984291) (lf 2885984291)) (lf 122060287918278) (lf 3514795) (lf 8412670160794827784246))) (node (node (node (lf 10000375941) (lf 9150566957436944203852) (lf 10000375941) (lf 10000375941)) (node (lf 12953526455) (lf 855785095410728998) (lf 12953526455) (lf 12953526455)) (lf 6913040483) (lf 1116998270033264704)) (node (node (lf 1319057) (lf 1103500665357533196) (lf 1319057) (lf 1319057)) (lf 8412670172896167502018) (lf 893021) (lf 954863182198259752)) (node (node (lf 14832378005) (lf 134703731900490) (lf 14832378005) (lf 14832378005)) (lf 120960038027404) (lf 3522869) (lf 8043681230626878980140)) (node (node (lf 88255274378863047984037892) (lf 7305793433487435923464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15101272265) (lf 3539315) (lf 1116992771199942710))) (node (node (node (lf 9740061023700435124228) (lf 9150593983432754987092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 106115691372703) (lf 909828291207708714) (lf 106115691372703) (lf 106115691372703)) (lf 57731273482311) (lf 1008918475777507404)) (node (node (lf 1252017190627065862) (lf 1103472078725873686) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 40136939708425) (lf 3178761) (lf 109958008471592)) (node (node (lf 2080595991) (lf 1103503968992739416) (lf 2080595991) (lf 2080595991)) (lf 1728595) (lf 3342661) (lf 954857686116761644)) (node (node (lf 57727112241189) (lf 738667310071709708) (lf 57727112241189) (lf 57727112241189)) (lf 999920078253867210) (lf 3539325) (lf 8265123235300205346880)))) (node (node (node (node (lf 1106053) (lf 8412670170690432434248) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 891795194960723990) (lf 11611185293) (lf 11611185293)) (lf 1810645) (lf 136348770959400)) (node (node (lf 11611021453) (lf 1117018059967381604) (lf 11611021453) (lf 11611021453)) (node (lf 5033746499) (lf 972881980096708670) (lf 5033746499) (lf 5033746499)) (lf 7315693645) (lf 1117012563415990362)) (node (node (lf 10805747849) (lf 1103475377931894816) (lf 10805747849) (lf 10805747849)) (lf 119310502109321) (lf 3211543) (lf 123152148201512)) (node (node (lf 12953329823) (lf 7305631303900850290696) (lf 12953329823) (lf 12953329823)) (lf 119311307415701) (lf 3178841) (lf 900819987877920822))) (node (node (node (lf 872488965) (lf 109958277152840) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 999887085186564128) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 981884783385329718)) (node (node (lf 86871083401350) (lf 1103503963624030216) (lf 86871083401350) (lf 86871083401350)) (lf 97926090784102505085681668) (lf 8121147495) (lf 136348502524010)) (node (node (lf 1269787) (lf 134701181108260) (lf 1269787) (lf 1269787)) (lf 1679437) (lf 3162407) (lf 819749697295401004)) (node (node (lf 15235063971) (lf 747672311913824264) (lf 15235063971) (lf 15235063971)) (lf 122059885166742) (lf 3506533) (lf 8265123229802647207990))) (node (node (node (lf 13221666949) (lf 9150593979034708475980) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 101166210482214) (lf 136352328261814) (lf 136352328261814)) (lf 15369789603) (lf 981894678989979720)) (node (node (lf 1812127763) (lf 1103466581033435156) (lf 1812127763) (lf 1812127763)) (lf 8412670172895966150788) (lf 1810621) (lf 1116992771199516712)) (node (node (lf 14832279693) (lf 16443179112) (lf 14832279693) (lf 14832279693)) (lf 5436465223) (lf 3359035) (lf 900814490588217388)) (node (node (lf 125355869642914) (lf 7453376393276635529224) (lf 125355869642914) (lf 125355869642914)) (lf 1777865) (lf 3424633) (lf 9150485886046581620800))) (node (node (node (lf 9740205152083120300038) (lf 116555346919508) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105565935550622) (lf 909820590197129258) (lf 105565935550622) (lf 105565935550622)) (lf 57731273498697) (lf 112159515033676)) (node (node (lf 12282159251) (lf 1103486372377247766) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 3293449) (lf 1008918473160097832)) (node (node (lf 6375596055) (lf 630578721601978376) (lf 6375596055) (lf 6375596055)) (lf 14698586323) (lf 3260743) (lf 981879283881033772)) (node (node (lf 1333122667058069512) (lf 882806691430170636) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 999919527894007962) (lf 136348770959367) (lf 8412724209487914467392)))) (node (node (node (node (lf 1597573) (lf 8265123239698251857992) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 828753601236353050) (lf 4228243495) (lf 4228243495)) (lf 1576312102422429726) (lf 954857688331354156)) (node (node (lf 13758734477) (lf 1103464381204840456) (lf 13758734477) (lf 13758734477)) (node (lf 15235326147) (lf 909834882237677636) (lf 15235326147) (lf 15235326147)) (lf 974931) (lf 123154362843232)) (node (node (lf 14563844233) (lf 1103500666699710496) (lf 14563844233) (lf 14563844233)) (lf 118760746303624) (lf 3326231) (lf 125351439925288)) (node (node (lf 1843361) (lf 828752500516749320) (lf 1843361) (lf 1843361)) (lf 9003002017000365523092) (lf 3391835) (lf 8043699250522946633782))) (node (node (node (lf 1409392645) (lf 8265096220299510841420) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091751) (lf 7453250307880231714852) (lf 105015777091751) (lf 105015777091751)) (lf 123710025212121) (lf 100064618692662)) (node (node (lf 5435957261) (lf 1103469879031496716) (lf 5435957261) (lf 5435957261)) (lf 125908377182403) (lf 66528440295513) (lf 954857684640038952)) (node (node (lf 14698111123) (lf 1103503965637296166) (lf 14698111123) (lf 14698111123)) (lf 42336231399437) (lf 3457321) (lf 7822284272944942678060)) (node (node (lf 8338730055520019054755) (lf 882806691161735176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 66526426865737) (lf 3391851) (lf 1008906378935009334))) (node (node (node (lf 188423) (lf 1117004865827815500) (lf 188423) (lf 188423)) (node (lf 21072527386) (lf 882796791798988838) (lf 21072527386) (lf 21072527386)) (lf 13134568226422340206628) (lf 109960223309896)) (node (node (lf 7748434236364146507923) (lf 1103475377126588436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 98531217785703672605851654) (lf 3162371) (lf 105559961894952)) (node (node (lf 990895282853200012) (lf 1103500669115629636) (lf 990895282853200012) (lf 990895282853200012)) (lf 53331750412361) (lf 3375425) (lf 8265060173910305767468)) (node (node (lf 56628003266595) (lf 891787499989942280) (lf 56628003266595) (lf 56628003266595)) (lf 15101272265) (lf 3187075) (lf 8412634137495366893632))) (node (node (node (lf 106507) (lf 9150593986731289870426) (lf 106507) (lf 106507)) (node (lf 21475368992) (lf 972881985465417790) (lf 21475368992) (lf 21475368992)) (lf 57731273269289) (lf 981901276328181844)) (node (node (lf 100615985488019) (lf 1103503964563554326) (lf 100615985488019) (lf 100615985488019)) (lf 57729796874309) (lf 3244301) (lf 1117004865827602472)) (node (node (lf 14966595743) (lf 6124994647185017716744) (lf 14966595743) (lf 14966595743)) (lf 14698569923) (lf 3457357) (lf 1008900881645305900)) (node (node (lf 7181033515) (lf 891789699013197836) (lf 7181033515) (lf 7181033515)) (lf 6241869901) (lf 112159246352424) (lf 1026926275271098432))))) (node (node (node (node (node (lf 548869) (lf 7822338331533634011208) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 891794095449096212) (lf 1417261) (lf 1417261)) (lf 14832853205) (lf 125353386082344)) (node (node (lf 1269899) (lf 1026943867457142880) (lf 1269899) (lf 1269899)) (node (lf 12953559225) (lf 108864000032838) (lf 12953559225) (lf 12953559225)) (lf 1630362445917470794) (lf 116557293109332)) (node (node (lf 14563860629) (lf 1103475377529241626) (lf 14563860629) (lf 14563860629)) (lf 57730333810761) (lf 3293455) (lf 116555346772008)) (node (node (lf 14966579351) (lf 6051225685288554807304) (lf 14966579351) (lf 14966579351)) (lf 46734814781461) (lf 3342673) (lf 1116987273641771052))) (node (node (node (lf 1204363) (lf 8412724213885960978504) (lf 1204363) (lf 1204363)) (node (lf 12886311056) (lf 972862188887408666) (lf 12886311056) (lf 12886311056)) (lf 15101321375) (lf 94567328956460)) (node (node (lf 647199) (lf 1103475376321282056) (lf 647199) (lf 647199)) (node (lf 8338874188302428700867) (lf 999907975907491910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859795) (lf 125353386098788)) (node (node (lf 14564139145) (lf 1103486373316771876) (lf 14564139145) (lf 14564139145)) (lf 99739700883462732043010058) (lf 3326235) (lf 7379517379178834346028)) (node (node (lf 123708011454609) (lf 7010510420318724866056) (lf 123708011454609) (lf 123708011454609)) (lf 14967005383) (lf 3342687) (lf 9150503894947532996662))) (node (node (node (lf 10000343173) (lf 8265123241897275113548) (lf 10000343173) (lf 10000343173)) (node (lf 828762948696850582) (lf 972867686445547556) (lf 828762948696850582) (lf 828762948696850582)) (lf 123709958062240) (lf 1008911878707740736)) (node (node (lf 10805715085) (lf 1103489670241091596) (lf 10805715085) (lf 10805715085)) (lf 125908377247941) (lf 16712106200) (lf 1116987273641295912)) (node (node (lf 12684845205) (lf 134702926594110) (lf 12684845205) (lf 12684845205)) (lf 121509793800333) (lf 3424565) (lf 864785693569187884)) (node (node (lf 6778331173) (lf 101164197412872) (lf 6778331173) (lf 6778331173)) (lf 14564368585) (lf 3482023) (lf 9150611981338590085174))) (node (node (node (lf 1368199) (lf 8412724220483030745172) (lf 1368199) (lf 1368199)) (node (lf 4362592311) (lf 972868785957175334) (lf 4362592311) (lf 4362592311)) (lf 134155788370084) (lf 954875280517398604)) (node (node (lf 14295408773) (lf 134700107366420) (lf 14295408773) (lf 14295408773)) (lf 44535120453701) (lf 3449251) (lf 981894675969933352)) (node (node (lf 2214846487) (lf 1103500669518282826) (lf 2214846487) (lf 2214846487)) (lf 12396644407632502292496) (lf 3547567) (lf 8265096202707324796972)) (node (node (lf 100066766635142) (lf 8191327221019652587528) (lf 100066766635142) (lf 100066766635142)) (lf 12765570287955625001034) (lf 3441021) (lf 8412670166292385923136)))) (node (node (node (node (lf 548883) (lf 918844282260521032) (lf 548883) (lf 548883)) (node (lf 11611234469) (lf 828753600967917590) (lf 11611234469) (lf 11611234469)) (lf 15101305037) (lf 9060565032)) (node (node (lf 9887797105876965343236) (lf 1117015860944126048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4765294659) (lf 118759604682840) (lf 4765294659) (lf 4765294659)) (lf 7315742821) (lf 1008926172358901850)) (node (node (lf 12416376969) (lf 134700510019610) (lf 12416376969) (lf 12416376969)) (lf 119310502125765) (lf 3277077) (lf 119853613269032)) (node (node (lf 1297089471455674384) (lf 693629116385280008) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 12544200348022960848916) (lf 3473749) (lf 864791191127326774))) (node (node (node (lf 1597587) (lf 1026930673049174088) (lf 1597587) (lf 1597587)) (node (lf 2523172) (lf 891800694129475616) (lf 2523172) (lf 2523172)) (lf 1843297) (lf 918834388602028086)) (node (node (lf 1302673) (lf 1103490769484300296) (lf 1302673) (lf 1302673)) (node (lf 55531042054213) (lf 999917871512141912) (lf 55531042054213) (lf 55531042054213)) (lf 2040053) (lf 9329000550)) (node (node (lf 972878684649324680) (lf 134701180911652) (lf 972878684649324680) (lf 972878684649324680)) (lf 112163810721930) (lf 3277089) (lf 8264961094718503436332)) (node (node (lf 2886000675) (lf 747672310303211528) (lf 2886000675) (lf 2886000675)) (lf 122060287918230) (lf 3391845) (lf 954863183406465078))) (node (node (node (lf 11074117765) (lf 8412724216084984234060) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 882806693175001126) (lf 136902151184567) (lf 136902151184567)) (lf 7181475939) (lf 918844284206678088)) (node (node (lf 1543675923) (lf 1103503963892465676) (lf 1543675923) (lf 1543675923)) (lf 7822338331541218279556) (lf 25502253148) (lf 1008906378532012072)) (node (node (lf 12684894349) (lf 16443179088) (lf 12684894349) (lf 12684894349)) (lf 990904631520952460) (lf 3359031) (lf 8265042159511796252716)) (node (node (lf 125905692565667) (lf 882780299124572168) (lf 125905692565667) (lf 125905692565667)) (lf 16711950553) (lf 3252619) (lf 7822320312737077985344))) (node (node (node (lf 9740205138888510980100) (lf 1026937270118940756) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953575607) (lf 972878685991010346) (lf 12953575607) (lf 12953575607)) (lf 57731273252903) (lf 1008918476045942860)) (node (node (lf 1252030384766599174) (lf 1103473178237517846) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 48933703852103) (lf 3211529) (lf 109958276907048)) (node (node (lf 4228112411) (lf 134704670769240) (lf 4228112411) (lf 4228112411)) (lf 6107603027) (lf 3162439) (lf 9150539918246993887276)) (node (node (lf 57727112241161) (lf 828753600296828940) (lf 57727112241161) (lf 57727112241161)) (lf 999920078253867162) (lf 3383707) (lf 8412697187890150195264)))) (node (node (node (node (lf 1138821) (lf 954873079011115080) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 891795196571336726) (lf 846771849111306380) (lf 846771849111306380)) (lf 1810637) (lf 819749699509993516)) (node (node (lf 13758505101) (lf 136347495776358) (lf 13758505101) (lf 13758505101)) (node (lf 13356277955) (lf 891820483728162884) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 1117012563684425818)) (node (node (lf 12416458901) (lf 134702523744288) (lf 12416458901) (lf 12416458901)) (lf 972888033719779464) (lf 3227927) (lf 123152416636968)) (node (node (lf 15100813471) (lf 720650712538939400) (lf 15100813471) (lf 15100813471)) (lf 121510330671253) (lf 3227993) (lf 900819988146356278))) (node (node (node (lf 1409359877) (lf 1117002666804559944) (lf 1409359877) (lf 1409359877)) (node (lf 34638307581975) (lf 828753601907441700) (lf 34638307581975) (lf 34638307581975)) (lf 53332287299617) (lf 981884783653765174)) (node (node (lf 1187857) (lf 134699302060040) (lf 1187857) (lf 1187857)) (lf 97926681115943860034904068) (lf 8121147447) (lf 136348770959466)) (node (node (lf 10404368998033136959498) (lf 134702523793446) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 44535388921925) (lf 3211559) (lf 9150404810258172526636)) (node (node (lf 11476983971) (lf 828755799051681800) (lf 11476983971) (lf 11476983971)) (lf 1777753) (lf 3539301) (lf 981884781439172662))) (node (node (node (lf 13221798021) (lf 1026932872072429644) (lf 13221798021) (lf 13221798021)) (node (lf 4228210715) (lf 972878685722574886) (lf 4228210715) (lf 4228210715)) (lf 1876069) (lf 1008916276754251848)) (node (node (lf 10403094675) (lf 1103469879568367636) (lf 10403094675) (lf 10403094675)) (lf 8412670172896167501956) (lf 16376365244) (lf 954868679756480552)) (node (node (lf 846764701211852940) (lf 1103500668712976446) (lf 846764701211852940) (lf 846764701211852940)) (lf 6376005711) (lf 3391803) (lf 9150485875051465343020)) (node (node (lf 125355399856260) (lf 891787498379329544) (lf 125355399856260) (lf 125355399856260)) (lf 2040025) (lf 3449251) (lf 7822338327135587500096))) (node (node (node (lf 13490069641) (lf 1117009263874326612) (lf 13490069641) (lf 13490069641)) (node (lf 1581121) (lf 972870984980430890) (lf 1581121) (lf 1581121)) (lf 57731273498665) (lf 1117004866834595916)) (node (node (lf 1237139) (lf 1103489670912180246) (lf 1237139) (lf 1237139)) (lf 48933166964745) (lf 3326217) (lf 1026932871938015272)) (node (node (lf 10805829787) (lf 7305577260705321746440) (lf 10805829787) (lf 10805829787)) (lf 1794259) (lf 3293511) (lf 9150566939844758159404)) (node (node (lf 1400875) (lf 909828289194442764) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 94567328481320) (lf 1008911876761583680)))) (node (node (node (node (lf 1138823) (lf 8412697192288196706376) (lf 1138823) (lf 1138823)) (node (lf 12953428113) (lf 7453232287984164061210) (lf 12953428113) (lf 12953428113)) (lf 15101321435) (lf 981879285827190828)) (node (node (lf 7527046280383705464964) (lf 1103466580228128776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 13624729795) (lf 972885277557784644) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 123154362876000)) (node (node (lf 14564139157) (lf 134700912672800) (lf 14564139157) (lf 14564139157)) (lf 118760746287240) (lf 3162395) (lf 1117018059967332392)) (node (node (lf 12953329809) (lf 7305649318299359805448) (lf 12953329809) (lf 12953329809)) (lf 14564352151) (lf 3473755) (lf 8265060179407863906358))) (node (node (node (lf 4630618117) (lf 8412670172889455689804) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091735) (lf 101166076461092) (lf 105015777091735) (lf 105015777091735)) (lf 123710025179297) (lf 100064887128118)) (node (node (lf 2214731785) (lf 1103472078054785036) (lf 2214731785) (lf 2214731785)) (lf 117111747322053) (lf 1693419988264484952) (lf 1008900880973791272)) (node (node (lf 981871590588432522) (lf 134701315325990) (lf 981871590588432522) (lf 981871590588432522)) (lf 59928551710733) (lf 3195179) (lf 8043645201829859950636)) (node (node (lf 1351717) (lf 891813890416492552) (lf 1351717) (lf 1351717)) (lf 66526963769417) (lf 3441003) (lf 1008906379203444790))) (node (node (node (lf 319495) (lf 1117004865827848268) (lf 319495) (lf 319495)) (node (lf 12953559213) (lf 891803991053746214) (lf 12953559213) (lf 12953559213)) (lf 13134550210374361710628) (lf 109960491745352)) (node (node (lf 1220629) (lf 134702523645972) (lf 1220629) (lf 1220629)) (lf 12027736546106338197510) (lf 3195139) (lf 105560230330408)) (node (node (lf 990895282450497676) (lf 134703328591940) (lf 990895282450497676) (lf 990895282450497676)) (lf 53331750395977) (lf 3408193) (lf 8412634126500250615852)) (node (node (lf 88858040197222780681601030) (lf 909801896888844296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16711885001) (lf 3219847) (lf 918839883945574464))) (node (node (node (lf 221195) (lf 1026940568653824090) (lf 221195) (lf 221195)) (node (lf 12953575613) (lf 891820490707484740) (lf 12953575613) (lf 12953575613)) (lf 66527500738633) (lf 1008922873824018516)) (node (node (lf 12282159251) (lf 134700241584150) (lf 12282159251) (lf 12282159251)) (lf 44535120437257) (lf 3260685) (lf 981901273039798312)) (node (node (lf 10671579287) (lf 828744803935240200) (lf 10671579287) (lf 10671579287)) (lf 14698569875) (lf 3490125) (lf 9150593961442522431532)) (node (node (lf 90068884478223274941366282) (lf 7969903243938975268876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321749) (lf 112159514787880) (lf 9150611986836148224064))))) (node (node (node (node (node (lf 286731) (lf 8043699260418551283784) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 891794097059708948) (lf 24741897609229) (lf 24741897609229)) (lf 14832853197) (lf 125353654517800)) (node (node (lf 1400971) (lf 9150612004428334268512) (lf 1400971) (lf 1400971)) (node (lf 12953526433) (lf 111063023091786) (lf 12953526433) (lf 12953526433)) (lf 1630362445917470762) (lf 116557561544788)) (node (node (lf 10805764233) (lf 134702523695130) (lf 10805764233) (lf 10805764233)) (lf 48933703852041) (lf 3178773) (lf 1117009263874179112)) (node (node (lf 14966841503) (lf 6125012661583527231496) (lf 14966841503) (lf 14966841503)) (lf 48933972254741) (lf 3342675) (lf 1116987273641803820))) (node (node (node (lf 1335435) (lf 1008916274539659336) (lf 1335435) (lf 1335435)) (node (lf 12282388643) (lf 828753601639006240) (lf 12282388643) (lf 12282388643)) (lf 1827035) (lf 94567328989228)) (node (node (lf 81605370723245044590002182) (lf 134702523547656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1613893) (lf 972888577166475338) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 125353654534244)) (node (node (lf 828750302433935496) (lf 1103489671851704356) (lf 828750302433935496) (lf 828750302433935496)) (lf 99740291179273090748661770) (lf 3178785) (lf 7527091331768779194412)) (node (node (lf 1335331) (lf 7231871349203642138632) (lf 1335331) (lf 1335331)) (lf 14161600663) (lf 3440993) (lf 8043735279319965663286))) (node (node (node (lf 11074084997) (lf 8412697194487219961932) (lf 11074084997) (lf 11074084997)) (node (lf 855785096552431766) (lf 828755801064947750) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709823844512) (lf 1008911878976176192)) (node (node (lf 1187981) (lf 1103492968776024076) (lf 1187981) (lf 1187981)) (lf 125907840311429) (lf 16712106168) (lf 900819985864507432)) (node (node (lf 10805747853) (lf 134703329247300) (lf 10805747853) (lf 10805747853)) (lf 120960038027460) (lf 3473717) (lf 9150449846254446313516)) (node (node (lf 3020201989) (lf 7305766411889671651336) (lf 3020201989) (lf 3020201989)) (lf 16711885013) (lf 3359091) (lf 100062672502838))) (node (node (node (lf 1630343) (lf 1008922871609426004) (lf 1630343) (lf 1630343)) (node (lf 4362592287) (lf 855785095679164458) (lf 4362592287) (lf 4362592287)) (lf 1099004218327990436) (lf 981896878013235276)) (node (node (lf 1237015) (lf 1103466581167652886) (lf 1237015) (lf 1237015)) (lf 48933166964805) (lf 3547567) (lf 1008916274136809512)) (node (node (lf 4228128799) (lf 134704670638160) (lf 4228128799) (lf 4228128799)) (lf 12396644407632502259728) (lf 3227973) (lf 8412670155297269645356)) (node (node (lf 12215181446) (lf 972852293282758664) (lf 12215181446) (lf 12215181446)) (lf 12765570287955625000986) (lf 3473789) (lf 954868681233039424)))) (node (node (node (node (lf 548899) (lf 9150503904843137646664) (lf 548899) (lf 548899)) (node (lf 12684992683) (lf 7453250300183650320406) (lf 12684992683) (lf 12684992683)) (lf 1843421) (lf 9329000488)) (node (node (lf 81000834017446539126980612) (lf 125351439941732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033730115) (lf 891817185193279550) (lf 5033730115) (lf 5033730115)) (lf 7315742797) (lf 1008926172627337306)) (node (node (lf 14563860617) (lf 1103472079396962336) (lf 14563860617) (lf 14563860617)) (lf 110514274869385) (lf 3326229) (lf 1117012562409111592)) (node (node (lf 10625756967207516225552) (lf 6125039683181291503624) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12544200349672429617172) (lf 3490133) (lf 7822320307239519846454))) (node (node (node (lf 1597603) (lf 1026930673317609544) (lf 1597603) (lf 1597603)) (node (lf 2523156) (lf 87967910199328) (lf 2523156) (lf 2523156)) (lf 53332690018385) (lf 918834388870463542)) (node (node (lf 1302667) (lf 134699301863432) (lf 1302667) (lf 1302667)) (lf 55531042086981) (lf 2007269) (lf 136348502524006)) (node (node (lf 972878685320429704) (lf 1103500666968145956) (lf 972878685320429704) (lf 972878685320429704)) (lf 119860459298954) (lf 3326241) (lf 8412535047308448284716)) (node (node (lf 11208532131) (lf 7969741112153366380552) (lf 11208532131) (lf 11208532131)) (lf 118761350283414) (lf 3424613) (lf 954863183674900534))) (node (node (node (lf 13221601413) (lf 1008918473562914892) (lf 13221601413) (lf 13221601413)) (node (lf 16711622839) (lf 891813892429758502) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 918844284475113544)) (node (node (lf 1812111379) (lf 134699570495500) (lf 1812111379) (lf 1812111379)) (lf 8412634141899923931268) (lf 2007261) (lf 100062403674152)) (node (node (lf 14832377997) (lf 134704671424600) (lf 14832377997) (lf 14832377997)) (lf 120960037978252) (lf 3408183) (lf 8412616112101741101100)) (node (node (lf 125905692565637) (lf 7969876220142187741192) (lf 125905692565637) (lf 125905692565637)) (lf 1843417) (lf 3375481) (lf 8265042170506912530496))) (node (node (node (lf 79791760605864921497911300) (lf 1026937270387376212) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953575583) (lf 101166479114282) (lf 12953575583) (lf 12953575583)) (lf 13208400238713586335782) (lf 1026932874287022156)) (node (node (lf 1252030385236402182) (lf 1103475377260806166) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 57729796874311) (lf 3227913) (lf 1117002666804314152)) (node (node (lf 6375596059) (lf 828739306377019400) (lf 6375596059) (lf 6375596059)) (lf 12470404363979179180050) (lf 3211591) (lf 8265123224305089069100)) (node (node (lf 57727112224777) (lf 747674509326467084) (lf 57727112224777) (lf 57727112224777)) (lf 999920078253801626) (lf 112159246352395) (lf 981890278997311552)))) (node (node (node (node (lf 1204357) (lf 954873079279550536) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 82470352060438) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 900814492534374444)) (node (node (lf 11610988677) (lf 1103458883646619656) (lf 11610988677) (lf 11610988677)) (node (lf 13624713411) (lf 7969885260326791331908) (lf 13624713411) (lf 13624713411)) (lf 7315497005) (lf 1026943869403299936)) (node (node (lf 14563942549) (lf 1103486373048336416) (lf 14563942549) (lf 14563942549)) (lf 110514207752328) (lf 3277079) (lf 1117015860944044072)) (node (node (lf 1319057) (lf 720650714149552136) (lf 1319057) (lf 1319057)) (lf 9003002018649834406084) (lf 3277145) (lf 9150485880549023481910))) (node (node (node (lf 2483101701) (lf 1117002666804592712) (lf 2483101701) (lf 2483101701)) (node (lf 1396180759832092694) (lf 747687703466000420) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 12986944728738600517712) (lf 1008906381149601846)) (node (node (lf 1140957193) (lf 1103463281961631756) (lf 1140957193) (lf 1140957193)) (lf 125907571876035) (lf 7986798647) (lf 819749693805658152)) (node (node (lf 10671579283) (lf 1103490771497566246) (lf 10671579283) (lf 10671579283)) (lf 44535388921869) (lf 3260711) (lf 7379562415175108132908)) (node (node (lf 12013854883) (lf 7305676339897124077576) (lf 12013854883) (lf 12013854883)) (lf 53332287332425) (lf 3457383) (lf 9150566945342316298294))) (node (node (node (lf 1105927) (lf 1026932872340865100) (lf 1105927) (lf 1105927)) (node (lf 21072691242) (lf 999900283486847014) (lf 21072691242) (lf 21072691242)) (lf 57731139018789) (lf 1008916277022687304)) (node (node (lf 10403111059) (lf 1103472078591655956) (lf 10403111059) (lf 10403111059)) (lf 56629748359235) (lf 1827007) (lf 1008911876090232872)) (node (node (lf 990879889287708812) (lf 134702925938750) (lf 990879889287708812) (lf 990879889287708812)) (lf 5302214727) (lf 3440955) (lf 7822338316140471222316)) (node (node (lf 125355869642884) (lf 7969885227341442498568) (lf 125355869642884) (lf 125355869642884)) (lf 15101272277) (lf 3473785) (lf 8043699256020504772672))) (node (node (node (lf 900799099506311300) (lf 1117009263874359380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 21475369022) (lf 891817192172601406) (lf 21475369022) (lf 21475369022)) (lf 66527500755017) (lf 1117004867103031372)) (node (node (lf 1302679) (lf 1103492969447112726) (lf 1302679) (lf 1302679)) (lf 57729259986953) (lf 3178765) (lf 112157031759912)) (node (node (lf 10805829783) (lf 666607517010395144) (lf 10805829783) (lf 10805829783)) (lf 1728707) (lf 3342663) (lf 8412724198492798189612)) (node (node (lf 58826892337187) (lf 101164465651724) (lf 58826892337187) (lf 58826892337187)) (lf 6510321755) (lf 109960223064104) (lf 9150593972437638709312)))) (node (node (node (node (lf 1204359) (lf 981894676775387208) (lf 1204359) (lf 1204359)) (node (lf 1581229) (lf 891813891624452122) (lf 1581229) (lf 1581229)) (lf 15101321435) (lf 981879286095626284)) (node (node (lf 253969) (lf 1103469878763061256) (lf 253969) (lf 253969)) (node (lf 14161600707) (lf 972886377069412422) (lf 14161600707) (lf 14161600707)) (lf 203417570787410) (lf 123154631311456)) (node (node (lf 12416458889) (lf 1103473179177041956) (lf 12416458889) (lf 12416458889)) (lf 1663051) (lf 3195163) (lf 7114375208)) (node (node (lf 15100813457) (lf 738665111048454152) (lf 15100813457) (lf 15100813457)) (lf 14967054535) (lf 3211615) (lf 8412634131997808754742))) (node (node (node (lf 4630683653) (lf 954875278034370636) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 7305766427282834440228) (lf 101717107859607) (lf 101717107859607)) (lf 123709958095064) (lf 1116992772475125814)) (node (node (lf 5435957257) (lf 1103473177566429196) (lf 5435957257) (lf 5435957257)) (lf 125907840344261) (lf 206716307161192) (lf 1026915279751708712)) (node (node (lf 10805797013) (lf 134702523826218) (lf 10805797013) (lf 10805797013)) (lf 44535388872717) (lf 3457325) (lf 8265006130714777223212)) (node (node (lf 6778298403) (lf 909828288926007304) (lf 6778298403) (lf 6778298403)) (lf 1549291054346960968) (lf 3457387) (lf 9150593966940080570422))) (node (node (node (lf 581639) (lf 8265123246295321624660) (lf 581639) (lf 581639)) (node (lf 1581245) (lf 891803992664358950) (lf 1581245) (lf 1581245)) (lf 13134568224772871192612) (lf 1117002667811340360)) (node (node (lf 1243039678052057092) (lf 1103486372243030036) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 13490512067) (lf 3252619) (lf 1116998268757737512)) (node (node (lf 990895282853150860) (lf 134703462613062) (lf 990895282853150860) (lf 990895282853150860)) (lf 53331750363153) (lf 3440961) (lf 918828889097732140)) (node (node (lf 88859811084653856798556166) (lf 909801898499457032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1794139) (lf 3375485) (lf 918839884214009920))) (node (node (node (lf 352267) (lf 9150612001129799385178) (lf 352267) (lf 352267)) (node (lf 12953575609) (lf 909834889216999492) (lf 12953575609) (lf 12953575609)) (lf 66527500738601) (lf 1008922874092453972)) (node (node (lf 10805764245) (lf 1103469879971020826) (lf 10805764245) (lf 10805764245)) (lf 57730333745221) (lf 3326221) (lf 1008922871206674472)) (node (node (lf 12819095707) (lf 7305586267904576503816) (lf 12819095707) (lf 12819095707)) (lf 1744981) (lf 3178833) (lf 1026915279886385196)) (node (node (lf 11544125578) (lf 76972793921548) (lf 11544125578) (lf 11544125578)) (lf 6510321741) (lf 116557292929064) (lf 105560230641728))))))
set_option maxRecDepth 524288 in
private def p17393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dbe183806d09ea16141b34149829213525a8c06316a12db60c380b289cf0f141b884e696d710d41b04b69851a0b625b3c26104292d960c6808d09f214a25b1c5bb01bd2d8628e813496bf127c0354b5d867e02325adc51116692d661168af116af157413b4b55886a063224fc49f09d52d4e14a82cc967f14b40c64b3d88620634594cb29162d2ce61c380de8a432c5c2908134966b05ac0698b169667158c2664ad58076022a2f6c2bf08c5145e09e85171619127e28880ea837306e424f45eb852a0b422f4c11902a9179e27d8515162d179614d82990955178e0358b05161917762888b168bb715342a041d780ba075a2eac0bf167d13ce1aa84f28b9b086c59e45cb80f62cca2e4c16516a503ae0b280ea8b8b01ec59c45c380a207422dfc30715a901ae02c806a80e30164038406d80b201b2039c05900e5077602e81dc811f01ec047409180f602420fec07f03f904d603e813485b7017c16d408b80f6022a193c081064d0b6602f82d885bb017c16e41e180ba07820efc05d03bd03b602d80ec81df016c07740e980b603a2192c0810649023603d808c87a312b41e845af8baa16ba2d5c5e30b9516562e685948a17173428545658bb6172226dc5db09b5158e2b285628a9715942a545a98b5616a22c7c5ab0b1d15f62d5857c8b7317142df45b78b8a16da2bdc5c50af516c62e285b089c717b427145598bda16e21b7c55906dd16962ac85a48b0b15642c2456b8ab215aa2cbc5c30b2d14b62e1852c89bb177426e45318bba14c2266c5eb099917862f484cc8b97178426645c78bce13322c3c5e50999127e2e5849e89c7171c24f436f8b0e0dba008c4e30021137626e801089b7136c0084b2f817a0164597413d80ba04f2586c0d300b62c3204ec083013911962578464865b022419641e580ca07920f1c06503c5079e03281e68407021c1014201810e08021ccc4b107310b8603382e088d312bc2344467895e119a1cbc4b1072d0e6e258839a80ef018403b44c7895a131a597cb3500d514fe10281d0898b151c0abc5c50a7d05560ab84d302a90f461e884c4831705b45978b2903152cbe0b6805d046a2cba28ec5db0a392d4e06680e896a305dc0594b4f805e0b4a5a6c1af03a92d2e09283ae8a1b170c28645038166031c065815e8a0315b427540a7814e140c280413d842e04f22bcc5dd0af12d2604380b2865f02241974b47844202ca5a2c0b30106056a5a1c57f06cd2d0603280b2967f0bf41b04b3d82da01f459e4003846a000a59ec0d3046a03c259dc33306c52ce6019808e960f0d4402c829305e20b6a037c06f014d140e2ed857f06c5031606280b280df140c277806e81d701640754b0389de16022e4c501014d075e0eb81de8b47178c2e4849e8a7301640f4803700d513ce21983668017026c10a400380b213cc2d1853903ba002c0018b0689e7016427985191605148628a85208acf17342b345778ab215da0dac08703692cde0638224966b2c640c54b3380b202dc045806d166313bc27d4b2f81a603a2596c3d30251150e2e885e30a8515562f185549657016405e8165031603a4594c5150a552c9e2c2855909fd2c96063821304492c8e2e9855e964312fc58fc4cd0ba2178c2f0453b8b8a14ea58ec04302bd0a260cc82889637066c223459b8bc6166a2a9c2790aa615722e9c5d50ba516262f185888aa7178c2aa825889d309dc27485528a1314242ee84ec963314ac277c5cd09dd2c5e02d80ea81e3016c0784b158bda154a589c22d15e72bcc25f45438a8608b227cc5dd09f12ae624f84cd1572171a29ec5dd0a792c4628180a68ae317342b84b0f81a603c2581c06b000203a226fc4df014d14562e6851489bf14542e6850281e3029c28184df0a2a03c2288c5db0a21148e2e18522836b06d41014533960614ca586c16b01d12c2e2ed85328a3f177428f456d8bb615b2584c0ad044914de053850309be145407545178a2e170c29b4b0781d201ac582c5111607176c2754b018a5216ee2ee850883ff021c0ff433181120cc2270c4e10a7114162f185ba83af14e405384e10a09074e0e9801903ad035e04280d6827b06b40ee40d781ae04f257fc02f03a1177e2ef84cc95fb021409e4551849603e4113824289cf12c415e8411072d06e62738550836f06dc0dc84aa95bf097c20a8ade95f703e41224af9812a0d3a57bc2a7069d2bd6259847709792bce2e88af18bc6150a272c5d309ca157c13b4aef836600c2274c4e90ab52bb613c82370ab615362f6854c95d712c41b883c90826038c1cc4ae988261352566c22f0a8b133456685448b1717542c545998bda1662573c0cb04492b9625684c495c717542a24ae1844602ca56fc19d012a056a2d3c25f09a910de21b85d30baa169a231c4af08c52b7600b802d05992b6e14e832a95b3022414e833085e70bcc4f082ef13ad0bce56a89e305e6275256bc25d09a92b5618282ed13b52b4e2b98ad18b86145a567c4cd0b5e2b362ea85e4836706c40d984aa959710341a54ac9894a0eb2563c40d069d132625684c8865702241954ac5899a09dc2f085e30ab92b0e20a8ac184c2135255fc4a104be105426a4abd87f60c8c2478abb87ca13342cc8ab98bda177a244c48f0646122255bc5d10b5b178c2d64ab5899a14fc2e285e69567103426a4ab1896a1302557c26504ad) (ReplayFast.packedGroup 6 0x2fce1ea8ae497e3019c0318371075d18de31b869b03b2180a5d5c2611755285e17b8a1694130bdc5044bef80ce019417b81ed14b92fb617b8a2e946f102426a499f80ca01845f68bef146e07b44cf4bef80ca01840f581ef13592fb6032806113c6298c0f48a4297d70194031826d048d18d6268863497d313c42b982f105b200140364be7851a0b9c16c4be586862f8e14b832a97c3033c09a4bdf86ee0a8c2554bdd87d22b6a0f0c21703c114860b580d30a412f6e061807697b3035457e43c388420f0c21f4bd78b8e16e4242459d8b7216725eac5590a812f4e1b884aa97a3113422c4a6b81f227c45354a678936299a221c40f08852ad613684d894d70dd41f585af0765187e15b82c300610c6610f801c85030b0418c401d8d3e00741408089010e2f443148ab5080a1a5430f867714d61ad230fc4110c3d2f2e2278ab8956b2ad4044808316892ad6140801d17a218a4339868b0d46021c5e586130d6a07e455a8a6f041207ac5234ab587fa2ad25e8c281098d2f3e2258ab8979b0224042840907dd2f2e01381e4971710345364a6b83f20c8c53546158b1e0e2200ec01d0c29187e12f861e968b10541a5401d815e0074041808504be06640ad8155168a0fd406e822f0a961334339c4970ce527c61e983ac8c47100c4f8454f8ba22bc4117428184a20a042a7821f0c29187e25884d48c3708bc2a585d90981185630a84b504be1a7c56b86230c360ff41dc84c10ba216240cc8083010a056c0aa840901ba1a1c30f4627891e189a599c083002a021c01381d504292cc622d8aed8b62151a56bc083010a104c071815c8d3f097c04180850d3d153e128854f050129ee53c860708e2182a53cc47908fe1a9a538c1c10a8b15141164a6d8112020c1a54a0f889a116a4f8c089010a107c1f7469f881e06840ad4673892219ca2a7c25f015e007404180850332153c0aa815b168a037407183f5081208bc2a4854b0b1e1a7c32186650d0e19a234fc49709991a1e1b6838a880b0224042840513e10a0611b863f004e1a1c0f2869f0502087c314428188121a5420a86770112020c0438027010a08142e1815505021ad40fc8323141e29c2343c6870c52184c34f8415081219dc34a8089010e1ad40e081f914770c8c51d4a0f941e08d45244a67871608bc510c54b0b2127c61b983f08d3f097c04180850332056a343c25f0106021c10a4647802a18e601381d084bb09740418015010e009c56b863596fa0852318c5c70b621162317c2150bc3005401381d48bb72e2c2434441811202141f9c375084e0fca19ec42108810ac6019806d1662171211bc0e7179627c4158833d056202bc57580e7003a020c042826304e6097c0cc8b450a9e05540ad80dd07ea102411b86310c7218bc31a836d07720e2c2c7863d091e178211bc4b5045e176c11b46438cda0ee433244d38d0e0ee434f433d867a0a2612f8288867b288457584d30a9e190c19e8631077218e2321c6430772191a2a7c083010a103c0cd815a89a7288457584d314ce0cf432183b91636191a19ec4b501060214132833d046e06242a7815515e203741174a6789a62bac31883b9163618e2510c087010a2884536825514f50cf625a826515d90ac605789f117960ac4130825f04e60cf24f8c083010a04240818154867b021c264863f0c9618a41328a6703f21ad2158c0af179602240418085056206240cc80ff021209cc0ae83f5082a132433b863f0c9609944f88a7904f20cf459942b197962bac041808502aa056c06e810302020fd420a8409099219dc34a868b06da02240418087045e15242c7838d05520ac435a832313ea26fc53581f90b952f2e0418085020a042c0aa4ba197420e22582cb0501d12f260d781e289b701740d484da978f032c1438224978b0cb4198840717192f0e0658bc182f202ca5dfc0cb17352ade55b84be85bf0b7c0184bbb80c62eea22fc44d08bd19be5df864d055a19ba5dfc2af055219625decb1f1561140628082d89777019c1d84bb980662ede19b808c976b13e40464b39807e2ce25d9c50b01bd05360a7814c8a130c041c3806d0a12037a29bc05b0a6d137e0b284df01dd2ec60bf8272975f0f0c1e582cc975b2b8c2af4bab882a026c0af4ba98896116a5d3c4ad09a916be14e82e085ab16bc2de42cb8596006c16a4ba5809e0d0c14b82cc9747152c1164ba18b1e17825cfc40506e60e625c2c48d170912762c485ad08b212741c44b9d81f20eca5cdc17b01650a66252846508c6015414c82cc97330dc41cc4b97858a119a2abc55715c608ba5cac0f904852e4e2298030972317442604b8f88a611440184af787722bdc1c44b8d86ea0fb20cac19508852c8e260819f964609e20cac19f032a02ca5c5c5b90b8d2e2621384d8970f2c7c25e4b85810201fc2ba4b11963e13022bac44d0915001e02e85750ae21384588800703bd031604180c4802f005c0e84b45882a2b7c12f8b449707101c1f84ac7865e0cc414b8ac68adf13e42b74b818076016c05c808b0b922dfe28884f696fb12bc0ea45018a0201b25bdc37507d52de61ed844496ef05c411a80e8811f02ec01e833f011d05360a684d4854307a409e429f85420a7c25545e58bca0b325bac371072d14ce0658283044907760d485390a660772142c28509a92dce01982fd067e01b45b8cb310119)) (q (ReplayFast.packedGroup 6 0x33417181db07220d14075802300260b3419980350a2613e433e89fe83b710540ed45378b120e220edc06b05d60bc40328a5b02ca02f40a28035019a015c011840906562a6c0408357052603ac29b85130a3613742bb81db05b9083e107895885cf0b9c03545618b5215822dfc33305991436295818c868b008c00983451321142e0b2843b819a2c5a13fc169031908d60b98b1680d716fc033806b150a0c24541406b80d610ec2df40ab973e0b32035c12300d616fc0338a2b00ce0c24516406b931a01ac00f85bf06120bf40a280bd006a037417180ab00ce008c0098993019a059411a827f031a14ac112850b1756037c1bf82cd153108d64bf85bf00d60c244d981451326033405e803501ba019c11a8275136a0dfc20980df02be141c2868b250a2213c45bb8539147d26d617181450b7e01ac17e83091366264c066823504ea037405580670046004c54c82cd175608924d9c06700ca297a4c9c06700c6285211ac067165608d4548406b8b7e0514033806500c62a0c52e8a13019a01ac13a827f13be2caa035c0dd00c6019c50980cd017a00d417180ab0046004c1128bab15420c0c5f78a9500d60b34276837f16c526461c882cc931b051406e898980c60184093497f8156098412f822492fb0334075497980ce004c0108b7d12510a160558285044916fe030806700c625fc0a289bd0b7e264c0b280cd162e145429589d50182063400fc433003d25de03f81ad09b925d601d867d817202322dfc06700c216fc09189d68b7f019c03085bf13a917be252839a8a43019c03085211396275417d89da8a4319f417789d885570b8c155443d8bae130a0a2c35b028a04744ba43d780ca01844d680c1131d0e560fc8aae8727019c03184a507650d6e030835b072626344e0439386b60bc45fe435b80ce2a0c0308067072626f2179c4a9076505160a2841717750b9e033806106b60bcc17382ed13c50d6e17a852085cf019c03082f313cd0516171897506b60514173843d05e20bac17a85ef07ae0e5454e45ef841e256a21ec14505ce10ee033897683bb07a40ee42e7828a0d6c4ba82e300ce018417389d713aa0be44e5806100ce0e5445683d685cf018417182e71162278417289cf072a0f5a173c06105c60bb417389cd072a018445783d78292111a1cac02300260e5420682cc84fb2bcc117420f8046004c25884af05a105164bc897500c2051408e89c2828b25d41ad8979138e02ac032806300c210f421d89b3023a0f5c4d1897d114e264426a81451312034c2f78217043626d44dc820f04fa08922f7c2e500c226ec171802300260b3419985ef0182018c4be816506a614da4d9c97900c226cc4ba42ab8cde198c1558680938f25e44e3897493170fe4343497992ea019c08e8393131a2a0a1c9c06705e225e21adc35b17e61a841c983b50d3611dc259854f097919f64e882e513c50e4e5f8839306b62fcc35080610cfa0eec4c589e5139e0ba44f349e586b62fcc350867d077601844c589e500ce0a9c17984c30ba216241c783f9084e1a324c5c35b17e61a8433e83bb0726148617882f715510e4e1ad8bf30d4225d40338061072627a433e83bb0a42262c4eb452180ce018408e89bd14fa14824f4c3c917e1271e0338061023a26f24c5ca9705fa2a7a1c9c35b12ea27a41c98bf30d42019c030867d0776271c0338061023a262a4f4c35b17e61a844ba89e90cfa0eec4fd811d0a4127ee5f986a100ce2a8c23b869a93d30e4c4ba49df846a2a3a1c9c39317e1271e4eb897792ee0c1c1848aa292ef2a7c1858aa092eb25dc033806112ea28141848a0692ef25dc1788a08893f127c29c497780c22fec4bb435b80c2007c1ad89c712ed276617489cc93a71134246845a938f0d6c4e349c9894a0eba4e3c01f17e601844e389d313c1271e030801f136704744e040038436000a1adc9c71366007c03389c906b60c2c08e8a9e86b72fcc1ad89d3877a0edc071868893930bd417b89c71366007c08e8aa8938f007c504801f00ce28124d9c01f0a42263617b8a8a8a43019c541401f80ce0184290801f131726f44bcc30915090d7e25784d4803f007c290835d06be25e4184830700ce019403180130042297c50a8aa3140e048c0668a2d01d6144c56884f909e214e452081d1040a084c2e289fa92f3007c18483070a420d6a26fc2350436137a1adc067023a2a8a00fc52106ba2fcc0338061003e0ed41de83b7086a19d43448993082204545cc401f8a42018403389d9003e0d6c1af89d7023a048c4ba899300c2019c031897f02ca033403289a90a6e086c26b89c6803f0184033808100fa274c4c583e9003d173604d834e8a430bc4177835b06ba0d7c032806113d227144c189b30a42007c26b898d0b9a2722290c2ef05e2018417689e7023a25e44c189e90a42048c4cb452182ca0f7c0668521162e263428983e90af2277c058c2930649007e058801f15f926fe0e2822c92df153c26145ef80c201ec04085ef12de0d0c4df4bfd80ce01844de82ef13892fee033806112f20bbc4ba443987fa10e24c1c06700c601844c182ef12fd265e0338061132e0bbc4c9425184a2131a5fcc33305a529f617882fd14f92a96275856d05b115be2b7808c849b093426349e980ce01844f48aa5061227624f4c2f105de27a25fbc06700c60eba5facaed0459) (ReplayFast.packedGroup 6 0x1e4609c83ec8f1f1e3c3c883b90f2d053e0a9814f02610fae01a806c86e70dcc1f541f1838207c25aec74d07721d22594c22716512cf63aa877d076e1db2079c0f302512cae1ba83ea965308a40184b0f803e17da57fc54309812be6229846495ef123c3ec4af3859a1144232435d891e0d724c7caeb17491fde1298a8c8fd30de411484aa8f9f03e44de83b106ee0b823dfc7bf0f611f363e687d30fd20edc3fb47cd8f9a0eec1dc87ce832f065c4c74acf95fa05521f5c40907d50a961bb82a49597180c23c869a958f03641d74ac1881e1352245cac7159507d60fa831f09152ade2268484955b066c5504aa3879e2c6a550c3cb088d0ab615782ad100d065620781948f670fe43d94a9f81ba2b3222dcbf508b50af615e8346953b1614297443d887a116a37ec3fd0df92a6e24a848d0f0d2a66593836092ff0ee41fe85450b56276422b897e887b16c421e4a9788e211fc38949d7896a275a54ac495091a1daa548c13302b12a3e12784c6878f0f1c5724a8587fa1d8a430c3fd07ee2182541c3fd07ee2042507c1c917ea283a3afcbad045d16762ce84848ebb1d743af4285959e0a1253ec46300aa0742535c61f08c5299e57f82cc908b10545d3483984962e522c6c41705cd15ee422883886bb0db419183b705520d741c483410af61632531ca63092e123c3994a638f4612443934437886e130250bca17092e123c3b54a17908212443ab485f81f2092241dc019005e0b3241cc83b07fe0fdc41c483b90760fec42f405780ae285c24784910eb1297e52f848f09221d6a52fc851092e1dea52eca5d08ee11e4371459187122e8c2c84a5d902a120c381467d896a12cc3d64099882a026433e47bf8f7e0edc3cb487b87fa0fe443d47cd8fc60ef43e64a5b8f520eec3c847eb87f21faa518caa9146210cc5564a4387ee218a520c08501060572061c19702be030c0944a3f81be2c040c64a2d852e0cb2515c05b161d2886510848f09221d82510c787092e217250bc773092e21220d9c1b303a128560e0822c942712cc25a87c69413098c272484787fe0fdc4234a078392071435e4a05889e22424ffc9ff07f60fdc42949ff90f60ffc42549fb839215124f7c1c9038a1b124f5c9eb0fb20fec3f549eb87ee0ffc3eb46c988fe1b221ccc3c9073127960e087108e8312343a047a78f4e0fdc3d447638ec60fdc3b244e589ca12fa4f1c48d156e2f4230ac4950b5516ce30a85b293c3105457c49df959e2f424eec493055e2e824edc4b3162127661b68ba093af168c5c849d5855e1272422c3f908020ff442249d187721ee24e7c3b506351d062488740939b10042e349cb876a2b924e3c4b709c5270e2348465058e2e4a4e0c375137b03e41d649bb81f227c213dc18904f526ce25989b290af0ee4588475d891a1d720efc02f0036077a3afc857092a124c3af48578f02125c42b475d8922123c3ae42a381ba186a0efc2a3052e077a4dcc3b90c37299c30d49b5891e123442c49b388e212fa4d6c29d0659267e1b68144932f11342468acf08b52656226848d17ad264e24184770e31067e132819e9323007c32f4641803e19024c6c3b9131a130a2bac48d0ae9263e0c880b2931b10542e8858915ed051622784b3028920a61dc83bb1051260e2a184c29303174425f497f8ba2130a4becbdf066117362e6838c92ef0de407e83b292e703f41bc80da92e308bc5d6827a8a9f153c558419f833e2ac218bc2bf062d05d60ba80b28cfb0b1c1a74627876e0ee441845f1876a2eea2f3c5d109790e3e1c785cd944208c22e5c01f0ca1172658f84c28b8b094c4a745a982d22cf2107c0bf041d14fe05f8be88a6f0dd45354521817a0632142c48d050913ce02e897689bf12c45e944db81762d7224fc0bb16e5117e06084f2888700cc2e543d7882a17321eac05b0b910e6e05b85c48723125c313435b80862f6a1a2c3c516e906860d0844285cf0f4c1d841c388ea070c24a8ba885bb12a412241e1835a078216bc42717190a16157845e841f0c1c21a83668353103c560418f892611620a2c4bf0b461742035c41502bd007e00f806b00c601844c1898080d701ac00f806305e2285a045c413073501ee1fc836d0711015e1fc836d0a6d007e035814506b60b9c03d808b041e048c032806100ae0f5c4c7801f00c20194091898f02ca06a202bc2e7079e01ac0a2835b05ce01ec045820f05de0d4c09183b5019a015c1ea899702ca030400f8b170be21a8428a84df0a56063c27284c2841f048c066806500c227744d6899506ae0a4c0b28b170a3615dc16e846d13c5022e04582e705c6008c009820f07920b32107c2e7011601ec1ad8123028a0334030833306860a1416b899502ca083a16bc145007601ec173835b024602ec4cb8165003e2d92142c07b00d601844b882ef12e5083e2f3897483bf074423341db882a0d320d4c18d02ca0334594408b8a4201ee035814505ce0d6c09181db035201ec04580bd05e200d4066899f16bd022e17182eb05e2083c109828480f70bc417b807b13fe02f401a8013004225f428984f90a7e022a03dc2f705e200d4066806503be298c03d8a4283bf02f4178806513de127c4f541a985e22fb203dc1a903d201ec05b853909d6144458584db162e0b5c05181de83b701ac1ad82e705ee0bc40918a2f00d60bdc17882e7028a))) (q (q (ReplayFast.packedGroup 6 0x167c30385e9823e17a2303ca4708da29a22f7c6b5015e087c31481f9049618a43098015010e009c0e88b648b3f26dc23689a0815f0c64057841b8106021457284c7023a048c0aa40af84a602bc139802703ca18fc32586b104ca29da167c0af003a09ca126c2cf04990c960fc8a38859f0b3c174c9a90d610b3e5728125098d093619285ef049a26a42368087004e021426381e31342261c174823d09ae25ec16789b0849b00540438027010a1a9c358824d0c92182c0ea81c5045a26144cc8af104aa2d5a192c5ef064a11b435386b107a21974240860a864b009c0f28325046e25ea192c02703ca0b3c4d884d7010e2684042898705d309544d242cf810a261c0b5808913560a4c1ab8029002a0f8c20d85a10b3e15c42bc82d9064a0b8c1748333059e269a2f7c99d135217bc23a847307a217e22f7c015004e17bc30349a98d5611d4309499d8c16005401385ef83c626a40f581d513391046017802d04550b1620882c50bde2e5a520c4cb145311fc5b54875895e21d219ec4cf06790a1e45a828712d11f1618f878c8adf0c0c18482f712b215bc4af428785e2258a0bbc027010e005404186350039030e14380c302ee254a143c3b501ed05de4ef87c5076a03740bb84cf09a2032c52084a3095a2f0c1438b4116c503b606680ec940f0ea418a49df8f8a04240618952926f12d458947c581ba1f144ef83b502522abc0be8237095a04c449b825293cb281c4f2877693bf03741da87c5127703e4094493780c62b8243ac21303a51f16061891d12a6043447e89690a16059434cc5150a56003a318c4a1075d0dbe58f89b2852312545e8401185220dbc008456f80aa06e2281c34305a511ae05d8645066e15ba21fc1710875108e2258630876f02fc2804239891a277a0dcc4af096217aa0bbc4a102f605dc1d640f789422fda061c3b510ea030c07b83b9099e2c6c2578a970e2103de06183b501ba12b4309861101ee12b430886130371030e1da80c308ea11fc06e84ad0d621abc07b81b9899e134428140f7894203dc0c8843f0759030e1da8875099e12bc25680c307760edc58d888681870ed443a838101ba12bc25684a1084620c406183af01ce03e425684af0f8a22440f381d9096e24dc11c846b0371030e25684af076a133c2508891155a221c06183ad137a079c3e281d9126a24ec0848431085e28a2061c4ad095e133c35586a909a20ea40618b9b087f133c26880c3155e0604059442390ea0ee423c8699087e019c1da8479095e12b4258800914f22fac21180b2887f0ed426784af095a12c421f80088d330ed426784af0d322c6c412469989420ed41d583af030a018c26784af0636041c223869900ea02ca43ac4af095a12c45f8887510e211e44364875895a12c423a847f10e92fc625784ad09621c0438384710e052fae26781a3088d2f9e0fc825a97a7099413b4ae9896209845744bd18392116a24ec49d0bcd2dae0e2845a872f1044162839696ab10ac26c4b2b86e22c8e07c83ae947f03340b28a3e955f1344267815894ef29dc2368a4a800f11b400344e9955e09942744ad5808e06ca565c6ab039218a255bc03700d906de0db81e294c3097c0ad44ff87d22f8a16dc03300d9075e2b584fe801f03045aa4009910621b41dc8890800f001c16d8009001e075a4dac2ed16d5017602d805d0471260607c812e88b72c4c24c845a8d430d441b1469d884e2caa34dc9b51126124c42e406f80b201ba34bc035019e02f4346c13517a601b2335c173087519561a98be68c8b0d5c14982d88c6f10c40b485208a1300d42844621870e0aca301c1990251175e03380630b6f0dd42db43c5878a2fc22dbc427076511be301846f0d42007c1e8865488df1a6c2598acb130211bc10f846f0b5a007c32a8acb0d36019c0328061004618840e18697095e0c5c3358a130c6e097c26a84090d1a0cac53083230d3911be565869b096612fc2ec85630bae16dc3228af100ca018c34e844f08de18dc55b824904c609da55bc4a7045a06f40e284650d2d284e1258bea8a7f0d4c29f41db8136076a3c6c48d156d0af620882bc8c7b12345e8441d81722b52201c4030839140617e803900d903ae29f82f115a203ac00680010a01102e10e80b2834b103c0d2833c8787102c1e1433d879e0cf231dc05305990696210840f031218f431d84d904c606943c6843f076a284c1e687ca9427284c59141a5834a2fbe13780b2905320a440b83bd10d12fb6027805302a90d36041808906992fa6042808907e12f7e07e82e1075d2f6e22882bb08c52f561fc84010cd12bce579846893b30fe44ec4bd38a3e13b202bc5d100ae285a3dfc0f7025d1e3e3c787be975b114c0e68464974705e40aa4a45948a279c0f48a64973f080c10a4b998b96007c1dc8654971b07e4104441d883a2e32103ca3d13f2081c537448783f228545ea848694e307045ac485387fa29c2421c85310d60ffc421485387fa10044294b9384ca096239fc73b07fa1cfa5c8c0a904492e0e09d8b8296fb06f41164b7796522dd61ba84aa83bf077c1964b7394ba0ee41dd86e7904e11e43734a7d83be0cc226dc03d09b506c625381b114f9296e0bf8afc802f00ac00b478f94b60ef43c74b65838228e2120c241022209225b1c24904a50d1e194834696bf10241be813b065a0fc23cbc45108c5) (ReplayFast.packedGroup 6 0x49c0318aaf02fa02ca0b0c1b900e1023e48288ef122602f42f14021800600dc10f81b905ee02fc03684eb0a2217f446084ad04a6008411988b7011e048c08888bb07aa22e2047c021116e030c4654021895a094c1198103022a22e445d816501dd006e0f78952800706e416580bf041e09a4106801b095e178404782b105fa000c462850109ea16141b1835506a623344bc8bbe80070ac41078269095e01540ea81af117e0b2c01080bf0bc2023c11088cf16a217d45e181ed1172058400188c285fb12bc258833305fa015416942fd8666231419a832d118d0b2e0dc82ca85ef17f446442cb841e2324158c205088509a6107820505ee22f2107c213056213cc10782e305fa0b2c493420f89e60ac410782130422248403f808f044205040a3890111ae00d40678067010601645df806d018a2d445e1893109d60584475892506aa14442b2826901d113ce10989290442023c10782b10a06249c146803905e2084449080830282051c48088d7019e01b412a84ed124a13cc0bc8b41123d140e1788213010612bc258804f08da24ac04d82d3004605040a38bbf1202235c49880cf006a0f8c0b7868c88db013c25784b108d90ac6109892c841f084c05f892c811f087c04780bd016e243c59288ba811f06e404784af0962087c102820f125a2564592820d00aa232400d8bf90561083e0478205041e140c2fc8443118917e6106801b095e12c4102805505a60ccc2fc82b1117517e6257805503aa06bc01084cf09a208140ad8443117e17e42c084ef00e607b446745f988be2334292c1810be9140e22188bc841f023c25784b10426249c027820f08db0a5c281420f811e084c49382111242243c495820f00da000401a88d70286240412a8163124a17e4292813507c611b22fcc58508be11b626b8930841f0d4427584f50ada161422f820f06c624c44978333073e17e44948b07126611b40f1891e811f087c10282a70072023c3058213125a0bf403684ef09ea160430786011255183e109892d0b0a117c498860f07ae0cba307c3df07d224040b1806d0d2e13ac27888d70a3a14b40078135125e034c08288ea8c17081410f808f00720a9c26784d1069e17f446488bd05fa083400d806d09ea161422f88cd0c02231c19583e902b5180619a86a08bfb081417bc1b90885023e01c890f12322c9417e88bb011e0bdc27d45f9895e12c400c8b4e8beb12bc2688221168e2d24041862e8be708cc051809f02e207744aa823b1271171625685c48b8302fc5b745bd818623722cec0c311b1162e2568253129211b449a456f87a601da20dc123022a22c4061889885ff12b412988a684ff14b413f42f789de01b2101cb2706c506e611082e304060bfc0dc896912b2257c17b8155115d0a1e0da8bc9042906e60dc828705fe080c17184d1115e25642b782cb0b3a08520dcc2ff05c613444ae81b90596006402a8b9e85ff080c17f830312d10bfe1018287115d0bee256825312a5006e017801b0c690a1e10182e3044201dc0248959040625a417f8967024a2532101c20305f60be417e896d116a04944a9420385c6080c1ad82870596257418488aa8597013c0dc4287850e0bbc18488ac84070b8c26784af09a212c42c582cb08360d2c10a829704060b422cec1b904070064101458b92ba0c2418288ab12b604944a3441b899e12bc25882cb00aa0d2c14b82d087e70fcc51e8a5903d227121f9c3f303da07ac4cd43f3946a07bc4d143418362074a192c72d03921ee215ec0c902ab012403b40a7857a182c0538483057a0d040aa86ad091e1974303867082ab0af43568325057a192405383f30906055415e83410112021c013808503c6197430386710a8a2b1419181eb1492095450e4325843e007412582bd002a021c01381d10836182c35681c106490af605384790682183c1f984770bf2181c2fe8323091e113c5eb815587be0224041808507f20fdc2c5859d057a038c2be819b02a916762ce82e887e7022404283f3014e1a4423c86008b3b2e2c33f458b87f60fdc3278b8b0cad15f62be866d07ee19a22bec3fb07fe1a3a20dc0a70bea11e431243458106021c5b3434194f6029a174cbd50cf60fec332423785820d12053caeb0be6106c053868b0c9608dc053802905c217cc30382e8846f1ad435183fd005219dc24782e10d620f4c220844f0d2a0db4191859d090a16f42e0858b0afa19841a082a7055e1aac23184a5159226f411b466187fa0224041842f13fa0cfc1c4464b883617cc351868b07fa110434a836d0be6029c01484410d2a1ad4358844f05c2105c2ce86770c0e26a22cec323091e16741f246078112020c15f83488be7029c01483d105c117be10c80f08b3f020c042811502b5106e053802905c209362078aac83f70f6c18d40a7883617bc05380a9044a184c35a81ef0106005404380270c6a098456086a315ae08b4345854b07fa13342478ac30ced02be2478ac4814f02bc547824d0d6a184c2f7864b0b3e07ec358847b0be6009c0f18085014e293c50f81eb04aa2d62053c089010601e4042846d13da294450d835704aa29dc52984d701760cdc52b816f014d093630985ef049a02a411286b108f6198435a84af0c0e0c5c33b848f0106021c1308ac115ae085442186a7837a1512303c083010a17a22cfc6b1004e078c0418087010a)) (q (ReplayFast.packedGroup 6 0x6be5f78b55016506ae15f8468834711c42598b1283230eb41d580fd05bd05fe015802f1076270c16840a5869e101c198834881430efc2c985950ada14ac16c80a5014206320b8c27309b10586180815f8c6e2c640474159801e2c0459c412782b6012c0ac412587722e1a091c26102b1047e0d18b78822b02245cd411186e20e5a085c2a707ad040e43d8a4310d503be2d3822481d3031c026809d082a169c59240c382fe2e8a049c3df0831023e05e806c80ff0b945b4407180c20324059406f861e0552034c3e915f9010e2ab8258806f0984049815e803710a4003c4090f21000e00180070036227c20d8003114e006e00d8007006e047c09288d50186246a01bc007122a00dc090894e806f16f400dc0070232044c48a4007800612b4110821f000e08cc12982ff00c2006c022810100ee046c47882e30b8a05944a680c1086a003c297858508be01641b3836912a225241a883330bea252c2148ada8037087c25680070466094c46e82050036230400182ff006e23c408789df0b8900de20e802189f61454285401b843e12b4003823304a6237400182ff0442010c061856f0b89001e0c48003043e08140038065004200dc17f88af113603040b2801b024e226411d8b81019a22a444b8211114a042c12a8355113a17d40c088b28037128c010821f000600dc17f801b023a090c44d88af000e01942688221050e059406080830286227458685150a5606345b68433116500de00d811b0036062426784d104422c742b740218036000c087806e80370084034801b020216f44a7401b831200840348007044204ac022801b068a01c41088143006e24fc0f68906806f12840f38065006d01c600d84d1036a0852034c18900d204ba010c0070312000c26884ad043e094c11f823b004204a44548287042222940a182551139008608c8007043e12b4129823f004223440b288e311c21a640774021823212b410f800704a608ec11f8065040a030c47c802112aa0f54108835b0a362504171858504aa242c4b3845f0a4a25aa00dc4af1699001e00180071146006c49c89350232167200dc1251269001e003801b00d101be08888a680d3087c00180f905fd006e0038101021a2374003810f021a030c4a74007840a001c034801b00de04944788b810236049446e406f824a230200dc01b0c6101a600d80070006128c10f820505fe226c4568897048a059405c8b811132047445880ef0a361614457805986a610d417683668037001c00184cf094613442568221043e0814033801b04a6092402c889b112e2e0444c859f023a128401b40598946087c25680070036094c1248119024a081401080c300ce128411088e5014e00de5b689bc8043232c47c8b8111c5006e0c48003099e128c110821f040a091417f88c111e22e0446e8045023601dc4a78aa1061e25341a78947086a0cfc3ce40078312000c26784a3043e084c003801b048a0bfc17d892306b60c440f58aa1129e1b3421a894c8037128c256821f04a6092400182130036019c10885f502fe008444d88a5116a22740f5851680430464557401b91420d6c1888119125e030c46b40078372084c10880030942087c010801b000e07ac5a588a0800f00dc44d88a5115e22b40b2821701820d4c003403789422d2a00dc8b5128623f44b48963023201fc10b816501820d4c00d88e48043128c12282fb0b16248c0f586ce803703340784003806e02f400d821f095a094c034823d047608cc0108211000606e455b84eb0a222c2c02c81dd014607a409e80ef11dd016647683d5161a23640a18902806f006c10f84ad04a601a411d8059046600841088003006e244c48881e9027a2c2c275816080d3016410f84ad0036094c1198003006e01a4088811d00de245c46a88e902e203340748ad109e206e448e81ef00e101be047801b095a087c0348111020623cc10c8167017a000c0d5807f0946094c1248065004200dc10281b911fa2adc0f784ed00de14c412a81cb0bea239c22b818111ea23ec236835911ed040e05e8003043e12b400d8253046605940c8408f843e12b400d825300d2044408e8059046600841088003006e23bc46d891307aa02f4091406980b2087c256801b04a608cc0108211000600dc0348115020604a40a181af011e07bc4a141af804201a4256821f00360164001821104a6045408181290286083405e81ae841b245c12a88fe835f008403484ad043e006c02c80030422094c08a81030252050c1198037035e23cc48485e303de255a0d7c02100d201640948143035e095447341af82ce000c10f84ad0036094c1198191806e03bc091cad109e206e403641038466040c11f88d511b6237c46c80bd0432077208ac059043e12b400d825300d2037449d410b80fe17ba02cc01b095a087c084811504a608cc01082110006016446d88d10282234c586851904aa138446f823b0542236202cc01b095a087c084812304a608cc0108211000600dc02c80c3128223e403f81ab019a17cc074851309ba0a2c25784b1012e026c169895b051a0a3c4b089ad12c9006e010801b028e08440418221043e24fc46e81410322241c061894f021606bc0f6c255128906be25182731682091200dc003003624540018021042224fc0418037044206bc06e8143120e09540b18b2f03ab1d7c13b41af80d2) (ReplayFast.packedGroup 6 0x2a8a096c495091a1d4a051c1c915061512032c065100e2014404880d0dc212341fc81ec80cb019440888130296205a032c0a3025a019440f806510420abc20086e508ea08e2032c2af09260192096c81d080220b4417844f0646123c5eb40a381462014403880f06da0fe4404880b096620342468bce81ef11fc23886ea8147028c40e881110460ab42008821047211c440f40a387f6028c24980f710320dbc40a40f781ee04b441b814b86460fec4ca412d8926019c12c40f7855e124c1fd80f7084620ca07bc32305a9028e1fd881310620db4417848f105a12cc5e54067889a0db41578401174208e425d8ab880cb272c4ec406393f61d32030c26d0511008e21383ac803f02dc0ee853901462c12009c06504a2007c009806700c20c6c587401f87a62c3c009c12d1322019400983cf01ee097c560401393d204b4032801f0026284c315401388de172c1fe8b99003e019403380630046004c55885d115e216240a58a150c2e06640cd8bbb07260ecc08e836b17560e2416682ab16fa119a0cdc06508de0ff40cc825f156217442cd8589096a007c20b84370bae194c1b6807b044e0f9420a83350c99052e55885d10b12172c00f814b072e175c329414b80ca03740cc8988825b175c1e2819b00ca018c030812d0d26052c2a0854915c616642c781fb0d120db41fa838b071a17c420b83e5082a161c19c8674829708bc032819900c6018406e8b2c825b04b4032824b0336052c23781eb033e09e41278247082a199a13cc4150c59093e0338061096a2ac425f83b908fe1a0418b8662848f052c0cd81eb033e17442c4846f00ca018c03083d3082a0664331812901ba0e5a0fdc0dd07a6180a0f5c06700c616320cfc065029604b4125846f033e18cc33c84b5077213042e88af1142a087c30e419f80ca066c0a5819908de0fd4033806300c20f4c09483af01ba0dac4dc8abd0d09066e032825f07a603dc26a414b8796091a0a4c35305b1019603283d3033d01960f5819f0292066c12780650c22181430489b30966112c2e784e306d6052a032c1eb0292066c12781fb0502066c0a4824f00ca07ac13c86a880cb07ec0cd819f05fe019403184b3029612a4504824884f309e40fdc1eb033e05240cd824f0d4a1abc23f81fb0ba22bc44df428188f211d43544279833e019c030827907aa0a9c18a42798b6a152c4df41fb80ce018c26182e705ee1084151868283d7067c0a4819b049e09e40f586110c1217fc25981fb037a06ac2fd860d0802123c23d8b1083f705240cd824f0c221824259819f04f217fc033806103f611bc1dc8afe83d7067c0f584a5029507ae031819b03d60a040a4824f033e12bc03384ab08c60dac15f867505ce0dd420b8693157a1aca140c281033d07ae0cf819b00ca018c0f58263050209220f7c48f164107ae17f819f00ca018413b855d0abe2bc42e9847b098608b40f581ef07a626ba151c3b908dd0a06254814a833f05240cd824f003e26442fb819f003e071432c81bd05fe01940318465094e196c1248479096628220cfc1490336093c4c8801f0bee196c2a183688337007c0cf819b17e6197a13cc06700c20f641404269892609a2123c06700c20c6a0cfc14900ce018412983dd0635066e1a381488297019c03183d3075d05260cd812d87a6018c03080f7025e04b40a581488337066c4c480dd098e26440318061033e172c09783b50a2d067e0cd806300c20f24097419b85fe131c4c8806500c6018413c85cb033e091c16e8263087211bc5cc83fd03360a8c09644398902067e0c484c71322007c17f862b0872067c1da85028873131c4c8827903120bfc5cc819e84f3062428083c909e5066e1da85cb0312019c0cd846f173a105c13c85610871145e30d83fd079e11ba281c4211775140606e897105fd0aae33782ab0ca11206031806505ba019c2108b9c88f7019c03089ce85ff0bfc1e9864085ff018417f447388e611ec4488481106911ee23d8475106111ce377871d08e61c82279c06100c604b224ec27116a90b5631e82d50f190116022807688fb07e44424175810a05d2236c429167911765198435155501a606a806880fb01f4515437d89560df41bd8030886300ec5db41fd81f228620d6c1ad042e07f21eac44b038a0f52214c3bb07721d3220ec41d145e10bc518441d886228c220dcbbf09b1101e5698b3487cf1b3436983b90d950d3e1a78bad0c3d0f5e54d87830922224a1eac47508b90efe099855287570a5417043978772262a0bcc17916a90da62598479097d0d8e129812a869f0d3c231435d85c227221a7cb8f039e11a21a4cbad14d5086e10d852a868f12e412942ff80ce0c6c320421b8a2a2cd210cc21b0432291a109c16304250856249821482c300e40b040598182016217ec491171902c61ab80b080ff0d4c03f42db816e0b6a17bc3c91655035e0be80d6850b124c14242df8922283a169c407068d0b2e2168a8485630fe41ae42a188fa264a146c05115dd084e05c818c81d3084c074428787d20cc2134c3ff055e0ee424e425988e220ca121c1e317922be211ec261174d089e1b6868707ce0374548421588022752108c48d092a1d12107c4b51641083621389c083db07142a241d7807a0acc0eb808c83d30ff442b41cb97e6094a075c35301d506e60b2818c836b129c114822714d5)))) (q (q (q (ReplayFast.packedGroup 6 0x6d6430886483071ebc5f38728824f02b4093415385ba1bfc1ff86f0825f0b04234406795d6019c0cf812e81b72e7c0a980da80cf04bc03381b5014e096410f81e880cf04bc001821f068e029413081a909aa0abc0c9806681b7129425380db030a060c26c41e9814a12e4053836280cf10240338315046e0bfc260848f0bb207a41cbc56317a50e3625a84b30f810d8e070819707a603d41b1438b875a0c341d943498fe60ff43f241718542109c0b8412f871606d41e980a509720d24584825315ce0c6c0b883a9025d0e2e053835d844606ba18ac49b096a12cc33e83150f4105e61e981790f7d0d260538b0900e108de0528b11093612d4259867d046e0c564ee87c0859f0b3c18a884c868f0d1c238847f0db50c5e3dd83b90f59064e1a484b9062e2a5c0c94339895e169a165c2cb0f3a10043d4431d8f7a0ff43d742cb87fe0ff43cc42b1814e018a122c2450e5e12343994245892212543e1421184221d043fd4237814a1b243cf4231952a1d9c248886e83d302943e1847f0da106d65758231036a08dc52e8261014a03dc1af83f5082a10241228b7308f207a437686e5089e0db44eb42458f2620cc413880b0772123c5de4231836a08c411bc261081e0d7c07b4231836a297413080f7095e0d7c561840908ee120c19c871f0dee0ac438642218ffe12443a141b5836a08562078aa2836b29745b981b503d21b9c1fe8bbd072e11e437684910d7107a605286c708f21e4a0dac0a5090611dc19c86cf0d821c7c1fe84911779047e165876307f21dba052c1e9023e0294084c413046d029608f81e9014e12740da80630192090c12082c3042a091412484d70212029210ac4af014e03f412384ab074e0e7418d40a5814e1274031811f03d2088c11080c7014a0abc0648241054e090c57381b501f20f4c42f812909ae03744dd8ac906d611940de82310a92152c2c7838d042909061e9831c814b17b415f84510149085650b84cc823f07a408f80a7031e0f141d581e9042a20ec14c8b9d04821194253838a8483127402a822103a108565b983c507560a9c52e849d014e018c0f484af058e0ae40fd8243018e09040de8461042a12ac4be836b06960fd42c8424188ca0d742528bdf12ee135c120418f8842063a1e2c1e908c611441708453094e12945ce838b83c6135c42f424f884e2dea08fc3c917b60e2a084c3db023e1114084824f04910ebe38983fd0e050e5e41984910ea10abe1cb82af07fa0ffc23c86f0872f0e5c16e840108f2213a1cbc86708f21bfa079c0e101e50e4e52f83b9142d0e2e1b882e116450e260fd84de86fb129c12241b1894e06c21b7c2b908c50d7605381dd88d20ae40ee41b183621192122c243048904461e48110869f11441ae4339890611dc38942af87fa0ffc41f4221814e066a0f4c1e9049a03da033c47108fe0ce438f87030dee019c38641e981ee029c157819303d211e4447834f05fe0ffc24785df0ab20f4c24e820d00c621f424481f904421dfa1a7c479014e0d3c24882d50efd0d3e273819f10da214c3bf41e98e321c6c259844f03d20bfc1ff848f1622177c1da8559041a1214191870a83d31c6c38c84b301ee029c0f484910d7e0b5624e819a83d3139c0f48700855f03dc238847f0e3e0b5415786f7132a0c8c1e9820d0e190b5654b847108fe1c7c24680f709ce067c38182d50d810c5e1dc831700110d26238847f152e0ee438143478ff211e436c433988e211fc24986f6862f11e4380419383261c4218ac40110c90bfe42a84790de90abe238847f152e0ffc37b419388f2220a093c19304be102409c8127013a2982150c375003503de15080f705420abc37442e78256011409742dd87fa100437940618496018216ac3fd13f50b3e1ff83fd107909ae1358062855f11e441642ad87c215d2134c28304d10aae15582ad066e0cd44f942ad94fe0cfc4fa42ab93ee2a1c19d8a80854709b41678226851b296c5aa8afc84f7037413d8baa800f2bac003400b84c2002a144c18307650a0621280b28027004c5a44175802605d213cc01306f909de009828c84d3004c20d425980260d3a128c013069106d600981b4822b004c08a417f802605fa0c8c013032106be00981ae849f004c5e0424780262e3a11cc0130815089e0098bee832f004c0cb421580262dda0fdc0131651077600989c28387004c5df41a380262f0a0cdc013168d031600980c4832b004c5b640b380262b82031c013016500c60098030800f004c0cd806306ea109c34e80070b5e06520cdc06306ea109c220800715c106565ce8170831f004c0ca414d8026188c20f81948147100415782690932126c2d9818e80cb08542f3406380ca018c051812d84be2112051c06300ca028c4098815095a2b0c3a4819b0dc5028e03184ad00ca2b0c0a681a3014604b41b687370ea2070c54787248387112c13289c70ab609da0d1c81d0e9e0fe437481c103f615120a6c3cd082a12b4223814d0915066e4df8aed038504b60e4849507f21512031c063102620640ee87490392068c40a406383ba066c031881d01471d2c40d84950145018e0ee819b07f2018c236812d03d712544fd412d8c4e2092031c1eb025a0fe403189fb0ea9018e1fc897f00c507ae1fc88310e9e07ac0fdc491105d07ae4ed882c83bb01940cfc0031585066e032814b881a) (ReplayFast.packedGroup 6 0x74c051407d82d601f2034c18100d1042620b841c81d321d407440fb836e0922051c061043e0424020812701f6028a093c04100ce04240ff875d071a03ec197813681f70c6409380b28147019c575857b0eba068407d82df014506863ae8a28826f04dc4238b20826f27943bb884d10f2221423e8a3a82131a7c14081a081f7083c35b40a38e2a1be4051870481e717445788a1481b72a7422f409794820b3a032c25f146d015e20482708083010404b8af908ca0d1412c826106be017409b80da8083025c08484690082025c16182a704f20194033846515f2129425381df00ae0ed423282c303c62e44253824701f6018c06580c901e5077e257834708122fa412b409783be2ba457c8261173e025c57941df95d611a40ef82790082019c25782a70756015c56e83b516460a34254827b0bc9015e261805705b909ee00a819717d9077e0ef869c84f309341e1818f002a2bca03dc3c900f509c6213853680cb010412580f900c9074616482bb022101ee17b80f905c20d3c15d846680cb0df42324041808201ec00540418016087c03280410596019c53181d080cb002c10f800b00ca01ee12f827080cb09e4020857b096a019c25f81d104fa174450b83930b1201ec153838500c909e6204833900150106020825f001509c6209835e84230de456384aa80f7084450b807b0eb2123c3b942678d7a0ff435d41bb848e06ec13c4257848e09e207dc27101f60922127c0710251091642c887f0646224a11bc3ff07fa1d5a117c1f90bb507462e481d11641088608c8a448423285c24b849100f621220f6c36d1575030e0618b5483d310841e787ce8023110400841d1896612d418b41c78ce60e4430c41bf83f218a20d2c78d140a12120c1c9a3149e0bc452941258df60c8c3874111848e0e22008c24f05ae0ca409d80308017004400581a50022002c3de806715d61ebc1dc81110f46067c399898303821b42088c01100161ef457587af077204443ca82a90f8e2bd42e8858900f605c43da411195d6004400587bd0f5e0ee40df400b842a002c08880110972049457581d10f1d052e39483fd0e59049603384c30ba22bc411681250022044400581ed00ce0ef40f483df098617442aa8af102960ff439681c10d99052e39487890306071c11781f904ae033c0a541ed80ce130c2e88af101c62df4162400b824a132c008806700162bac1568383064a116a0a5c0df04ce0f32005c1250996044400880670972002c57582ad14520f9a005caeb0986174428285ad09960ab4226843d001618f2092c12515d60444008806703da0f2c3968491029507b6575806703da08442e48b21077219f2108c01100ce124439481710e62267c39541ed84c204941e28110824b2bac00884b9024a084424681ed07cd049657581110022019c26185d10bb216ac2b1848d048a1e2c3d5827b0c350446008823700222bac0888221091e0044033812516410446033801102222bac2e4848f06de1e64130835f08121e844cf879a82230044088823795d60b2a110c79907721e72108c9d10f550446008811100ce2bac0a5c5870ba612fc2e4812589660c5a088c48d091e1e7a032c1250b4500460088065096a019c25f85d115e217642b18bd30e8a285436e40d1874e10041fe885080470dd401140658222004413084b500ce2bac3f380d10296010412687df0ff61f441dd806481a30044068819f0fbd034625a80110972019c57587e70fea0ee425e85d10b12098403287fb01a21f441af82a9081201ec3f741258892119a008c0110223019c169410b86b6268a008c011024a044408584b903a2052c3e68171096a019c108839500ce1244110899f0e79084639d87e30fc212441fb820e824b042c1088011096a019c575814b097e2c842e885cf06920abc11b410b82160f2c008410b8022019c25a8aeb0296049425f85d102161fcc3f687e506da0bfa085c5ad021618f2092c26116660a840cd4011842a0042020c40f06bd004603382d300222bac25a8067097e01042e883b915ee04920f7c26309b100460088ab1072e1762008caeb00220e7425a8067097a01042e881258b56049420087d8837f019c25c80d187a61fda020c7e30faa123c1ff8b20802312d40338aeb002201044f58b87091e1f543eb836d076501761a2819a80830984204835e8023019c57584b500220d240f787da802312d425e85d10b5a274c226848d08b201042828b850b9e15345c389eb07be153c0df89d700ba0abc0688010836b06d443083f910f10f66202857c87ab10043ad41d18bda06ac2298099079607421e6cb610a0d0ece0a287dc85ff026c17f42d384ca0eca15cc2b905a50f2e13083c5882a0d7a1dec26107ea0d7a1d9c4b509c90c961fe8324874f21041ff8868873b12442478738872b2e1c09287ea846f14142aa873b03f218542ba83f5046e0c7c12743838f560a44394436f8922123c393400b837a0a9c00540a38772028a07bc0f708e50d8e05d843082ff009c0bf428581820a12075c0bd01d50d1e0168b5e862b11441b742ff87fa2632092c3fd024905fe00c817e850b0d4c4da41f585fe2cf20edc4010509002e00581f503b50bfe5ae8429077a1d9216ec0670af61722157c44d13c60e0c27142ad8f560ff43dc425b8eee0ff43b34237872a07e412d82ad0fc107a63d383fd0f65)) (q (ReplayFast.packedGroup 6 0x289c0228a0d020205844d1404581820d5421780451436034c2d44045828604b44f6403983ae023c52b807714aa294c01c8a0d06aa10bc0b78b35008a146c52785a508320f7c1f18ad914a100e608080391345023e0548a270226001403b82a70152289c05e8a0d14a6268c04783b681a314440ee40a9854e01dc00280a9141a02f60808a0681530594529807714aa003c29484f909b627b40a1821b143501de1e9800480e7268c27782db00e627b407483f2808b101c03f4039828e127c4f64005808a046c4d18117144e001452680d1007202f403684f50b0a294c054845f14ad011652a8005149a01144d18301000e03740718005099201145268a5513460c0403b80eb03ea1244414883681d700145268a55008a268c180820504c2268c1af8443029e27b2047c13f09d62d6c50d407780222b32002c0ef149e001408d89a3022e041451380eb141900160778a4f14aa01dc4d182f503820ccc5298353011e02fc51380050aee0722002c33301de293c071864505b229440028ba500da2dc44f6408f86a60bd414285810ae213bc16c8005011d07060778a4f05ea038c31d829714a2070432289ed0ae6051c0a1852d144e286c0b181e1801e294a03bc053012601da075c0eb14a503be07180530bd60a5416684150796024c49a80ee808b024c02241dd966a075e09f8a1a83ab2cd450641c989ea0b6c0a389ec83830bd41498357154a0b6a0ddc113144d06d64d18033052e0a545288a4f030611aa0bfc0bb040602320adc33f03ad054e59f8582825b0cfc54c84da819704fc51340b5811e13c4296852081530e7c0ad8a4e8127054c0548093036a03244d1803301962954049812d14a610d404784ed09e213e42968213143606ec52680b506660cdc0bf41bb8192268c019812d011e13b427c84db14a506de1d48a0c83430ccc19b8a2d14a102d605a808c819703240658a4f012602a40d081b58386289a0d0c9a302b6294a0c0ca1b02ff13fc528415b874203ac50640cb873e024e5298a57012610cc065411f935a2942049ca57018e27b404980cb8196289a049c11f02d2294c1aa812d016a056c2c085a106c20ccc19b833f14a229340498be282b704b427782da82a7031c4f6414b8746295209bc30514b104b65298a590612047e06489a281e7294c52782ef14b103461818a5880370c2c52c40118036004406880f3039a0682068c01101a2099453880d10022047c0fc84e881a30344008831d039a05fa079c01b026d034606880a501e5034606880f3951e004411b81cd0439034606883af09660344107801b0342139406ac2631711034606883330022070426580f306d228542a3853b02ae07c40f9820904160784019825881a300440a981cd01a1006e00d812d00220fd419c82cf012f040c06a401b957e0fd404b8be9003504b61fa83390296060409682ce829700440e483f504be025c5d38a370022081411b81f903fe074c490401b803602ca08fc71507fa1c12081c0a50521025e12f83f5012e2e9c08140978af606ec11481b48023004410f8097047a00441fa826714820ce412d4097812e0044256825f0295025e10f80118022047c0ad81d503ba06dc04b85d0836f15ec42181b70985025e5788843045a06f4020809683bb0754008800b108507560cf811e8377132c514820e836f0ed4106418190e20ff4443415b80ce067c421413b84ca056a08fc011047a019c0c0801104de096c11e811f07ea04ec15f89e1069a07740ea814506d6006c031413b802208f400583f50022047c0c0823d04de096c0fa8983037a07744b780dd095e07fc0ea814506d62fa40db82b9013207ec09d81ba84df08f42658a2904cd08f63b683fd0ef905fe36583fd0d990046256801102960fd411e414b946e047a008c2610022096c08f8267137e151c2dc814b02660dd40bf41dd8ef20ff43b4414b84c21cfc008825b04ce26fc2a08b1517262a3c0a5417f823e0fd41f887c503a900461308181023e0fd40ee81bd08d206ac163817f00210776130811f030207541fa84cb045a151c2dc826f08ca12942248be9090a077418f8b8284df09840c0811f095a0fd400b834114da02641238b7483ab1dec1fe876a831709bc5aa415d8016200c13287ca80bb09d413e842d04f2200413a805d0f9209940ad818b10b609cc562405d84ea067c44a885b091e09d413d818b0a8a06f424e805c82b7056c06e81d482b7105404d8261175605740c483be80d301a40ad427d911609ee00181a884f3087c13ac7850e42073444a4273891e2252138c3e9065509a64f7871d03821e0a114c25f0789073e2488486839b070417e84c5142900c60e781cd006103ee25380fa827704ec11440ad815a09ca12ec351066a175212cc0b7176a14d20dfc1bf0d6908a6114897284af0bf4401423790ee0ff4446421d8e2e0ff4383420f841e1bfc1fc8708841f0fdc37e41df838a265a0d0c6d507fa1b5a0ccc1c503921b0a0c5c88b07fe216a0c0c23707aa1d9209bc7e707fa1fd204bc09702a5049e00580d580ce049c0c0841504ba026c10e82691756298406a8227026d06060cc818104460a8a0c0c127082a097c13a81a10106025426a84d900c6079c48e893d12ae06140c0896911fa2434060818a8343097c093841500d62984070813789b2060457e83e90695049e22a821f0147) (ReplayFast.packedGroup 6 0xe4529406f8182294a022c09314ae00144f68083032900e652a800105da00ce01c8a4e8037295c1cf8033003600140c1835b13d9006e52b839f149e003452880010036280a019c39f149e0034528800114060b8c00dc3a10c8a01bc506400d94a601145138033149a006c0008a03001a0e7c1d08a4f141a0d4c1728b6900df2b4c285400d808a289c52980c114ae05a4219818d001a149a022ca530066293400d800d09d60edc09089a2801b00cc526801b0ada144403f800d149d006e00289ed008a026c0008a0314aa00144f68045068629341c3803f14a60be4199801b1436033c59c850f0ad60ad422a81d3000200144f6804506862934501801b1436033c1998a5314aa2ce401f82f9070e143c2b582b5146a115c52c4045806629340008a030036286c0678a551672141c28e8045144e0cbc1ef8135013e05ac2848a0d0093041c4d140458002280c52a801b1436033c0b1815914a500ce002803313d9006e00289ed0036295c0a08a2707d22f945268a5314aa0114199828705f200045018387007e0a2c14e82b3149e159c2c08284808b00144f68a5514a6006c52b8141144e10d41f48be5149a0be40008a03070e0cac5ee828b0142293a00dca53000a27b452a842f0282289c0b480c1031a14bc2c28045149a006c22f4045818210bc0b4818d0a5e161417c845e8043024c037401b85da006c527400d873e011452b400594a602ec0008a030076008452a8005149a0be41c384db02b613ec0068bb2800b008452a8a530002280c01d800514a20cdc1a8813702fd001603b8295004229545298001140600ec00d800514ae10bc1aa817f0b820ccc4d18adb00920c3c055400580ee0084000800500730ea4095400580ee006c14a8093007202240008a0300760b6c002833315b609c41ef808f143501de0108a5514a60004501803b149e0bb41a981a102fd008652980bb0002280c01d80770172293c0548a4d02420084513810f14a2283419b850b16fe0232054c353015102e605d8001140600ec188839f0746295c5068045019a144c27c85bb09b6023406f8a4d06660dfc0248b5281530cfc172817e80ef294c0008a030076268c24f8a4d00ee001419b802114a101de52989a3093e293405d818300360e7c5288a57177213ec28a80458002280c1d1805280670d0c5164021852e0224049802105c60c341898a4f1346294c05f82db06a601cc27585810ada0b640068077141a0e8452b804516a2289a010c2970002280c010801b073e0e8c52b8a0d02e610ec2898ad109f213c416d89a30092048451383c90b7e25d2010ca530042268c1e48032804302ec0108a4f06a60004501803b052e14fc036852309d613b427a856d09f2161416c800d00ee28341d08a570152286c0b78be1011a0f7c1998be2808b10cc02240a9852e293c01080bb0002280c01d806d09ea16141a984eb0ada0b640068077141a05f4044809300c501de29f8ad106a62cd411a8a1b14ae2cec1384033974a27b40108297149e0d4c0008a0300920b34199803314aa01dc0838a2712ea2c9c14240778002024c1d88115025500ce0008a030242043c5138a0d12ea059405484f680430a5c527800114060b8c176818314aa01244c7812107920b344f68a27021e0ccc4ba80211419006e171809300ee006c019407785c6024c52b807702aa02e203bc9ad05c6024c199834313da02f4506815500ed02f60008a03012605cc21d851302ea13e44ba8a268173268c00d82971789006e1cf801b14a9023e0008a03019e13ac28e813502da068c52540538cd62832025c333066e0b3402789ec807b0edc581825c806705544d14001926a000401989ed0126012c01e803313da00040a88935156500f60d4809c807301bc4d14033800210b401c8a4d007a268c0198a2714a6011418383cf14a9011605b82db011e13c413f8a56806700f44d18033007229340298001027e286c0228a0d0806294c0da8077000a0ccc19b832b14a101de52989a3060e052c0c1404581a605ac2ee8a53134600cc05b84f709d62ee404682db14a20ccc1838297175e295201ec1bb14a6000401c8a4d007a024c08d8a55085a06242228045149e0bb41a980590202283202cc165037202a42934045861e0ea4173403d8176294a01cc039016e02e40dd89a2807300e452a811b008a268a01cc039141a00f4022c49f14a500f608089a2807300f4022857309fa00e40468a4f06660cec08f4045800210b4568852d166a06e40658a1a80731954529400585b602dc5b8400194a6001403b8a55086a00045134005800a00060008a5702f6024c1588a58800b00e4526807714aa294c00282e3144e01141878101149e28341a98165015215fc02c40a98ada144416c800d162d01164d18a53144e000452b8039149a01dc52a800505c6023c4f681431436058c007852b0a2a01140ea408f818200cc16d84ed09e213e4296808d1772084c1998180808b268c0008a5700ee295452981431436058c007852d075214fc527400180ee295452980050002283408089a3011e0114513408f800203fc506404585c6036c31b400194a601dc52a800505c605cc02289a3011e14440688b17144e00040af404580ee039c20b8039149a0114002408f85c602fc1aa842f1685011618783b0807301dc52a8a53000a0b8c0478a570072))) (q (q (ReplayFast.packedGroup 6 0x4e234864708c6005c123804d095e129401c82430056030c031803f039605c42638a7d0132004a01fc065033a2b3a01ec005057a12bc2348463094a2b52009c00b002500e602881b28013002412681e88013029401c84b3001a2bac0088009110622240ef87128013004400680a5098600e425984b90772002438181df10e500ee248822e801f08541ae800f003900ce00e81ae80570854006402995d60042010c0970206002a00ac613004a18fa009c25300ba0aac37d80250f4900360098015145a1a74007803b018e065c24e800d002600540108465053601ec56e863b159d008624e84af00aa11843f4819b03a2299a00ac01501f216dc009800f08d20cbc010803b093a0034257819b002e00a40cb80c7159e0a6413b402986e2022c0728110804311441524015801a0eac3cb82e08027003c01d800d062a0b84063801306622d12009c375084e2e72007c00f07962e4410f826d0c8e11942538838801f004c547800e8027071c0068029002a12bc1708ae9059a0a642318b9d01f2135c07d400d87a200340538607002600840e383d3007a2ba4015848f09a5004e01980890d6a19dc009848f0d4d00ae3218676804300341e8800f888200cc044800f0d4e004a007c033014e01040de8b21096600aa006c00d000a0902006c2c3056e07ec006824310bd0036257800d0fd20b0c15b81fb09560dac13682630582004415f82a707a211940de8031000a03e41e98533063604a41d280dd007e019c00785cd004100fe0088a210b8e2b140ab82570e8d0036230800c807b07f40438a75010a28945468233007a282c01f823b04aa2a4a01fc085144a2c3428c84e10a2613e429e816b01a6022455380831402021c53a8079004e299410b813d0442170c08c820513ce06b405b839b064203c201ec233010a2894586851309f20224553808314020d8c554403b893a018a01cc0a5097d00d622589bf038a11d4598403387b20042016c1c50e1d00ae348867107f61512012c1d9000100865f9802100562192010c86b00ce21ac0128041037a008449b87a8805721ac093802180421d9433f82d4804b00841e587648047113c0e7402190d2073437f401b8e2e22340e6877c801b119422984a7094a11a415b82c3035601041e8832d03c60034009824701fa092426b89ba8027021c04180a70d6a19dc220869516ce0c8c0df8a72801b0034002846508a6078c1f981cb04460c640d7400d88d20b0c23283d1035601043098247025e1c1c39184a50df6100424783d301ea008c4f8870f024a105c0f64005800a11a4232830f05860c4c4e4800d01ea091a006c00508d20c4c232830f139206ac02083d1010e020c0538b670c520434103400587a22f24023800d010a021c0418089014e181c31c8441043e004c11980f90bd200145458a8913f229bc5118a1106a202ec10b807c8027029c044825300162a2434a86b5064619da006c35d0019003e084845d14610036064800d008e091c1288224801b12bc0068313061e1184108400d801a0f4c07a84631592003c070812a801f00940e1400d87a60de4016802500562f24023800d01fa07ec0c88249030e01d4031400d81ea0de401283d1075a10ac1298239002d00065298a590002280c00289a3006a003c0068a5106a202fc184806d09ea16140098a0d07520e8c1b38a57085e2952009c005134629641848001140600d405f806d09d6144400d4005801e00840028a5514a6003452880011406293401f828f05f20cd41c382b30ad2165c52c8067078100160028121144d003e0798005144e294c0078013017e0122009c00d14a2293c322857709ea0014513800f0002280c1f58048801f003c0008a03141a03340068a51149e0a4c1ab805f000a289c04080330a2615e427c80b1064e004c52b83e3143605044f6803b0122137410281a703ee080452340138072004c50d4039800a289c04281c280270014513817b0126004c523825509ae292a019ca0d003700045018005144e03b459a843f0466286c52582831761003e5068a53001a29440028a27066e27b40a08a1b02d6000450180cd000a289c0068a51001e144c28f813507c6295c0bd80c4801f05ac000843b140500160008a03003605a452980c1086606342958515000a00e402940058036294c21980c1000a27b40198a4d012600f4199804f013a003c20b8189001a29440008a03052a012c1bf841306e6048c06b8a0d147e00d4085403d8036294c21980c1001a29441ac816902a60d9201cca53149e00f40c182ed007100f60068a51052615c40a48a528067003c00289ed0036294c219800d14a200f4085400f8036294c21980c1001a29441ac800114060b8c0078a4f0066293401f828f066a00f41b089a30b020c442b3862114a900ce0078a4f05c6006c529843302d20004501830f0066268a007c2e30036294c0b4800d14a20a4c02c8a4d008a29540a485730a5a003a02cc00d14a20a4c00d8a53086603041ac833506c216042b88148808b0b8c00d8a53086603040b4831300e6143201cc10f14a900ce01a80b480370034528801b06a2294a00dc01b14ae062401c800114ae024c0228a4b00de016c03b821900260614506801b14aa0624529843500b200ca02dca5700be293c02d81b680ef0114525801b14aa059c0068a510102159429381e08073) (ReplayFast.packedGroup 5 0xe62001c3d704c2000a006c1cd0e39000e0018a368017000c26a400797e6001c004caeb0011001e003887f005a2204003887f0016212c0ed8aeb10c5001e005884b000e123c4404007800e002c10a821f007227fc3f881ef1589001e02e8775001608544ff800680172bac10a80110006105426a819f04be1dd43f8800b005607ac43f400b8eea1edc1328a710e1d001e0098880800712c400180090015000e0038071000e032400181af1611001e003800d044605dc0d7400d800e000c25784ad0962074c17d825315ce03dc491833d07a609a40c985c48017000c25784ad014e17845658932800f000c251800710be2bec1258b37095e074c07c82330942002c26b89bc801712bc25683d3023a03dc49e88b511ca24cc46788fd019a007a003c003001a002c0f18019005e0f4c25784ad0962001c07b82d112ba22d417082eb12c500360f180c9004e079c112826b0aa1002e00184cf03ce00345e38447096200440068bc7047e12bc1258129166e002c06e8b450eba2b32006c4a3130214cc5ca400b95ce2cdc26784d1094203e44de898100d20032003cbf3000e00ac00580151046001c10a882b07ee00843aa821f079600e40f78016802b00543aa8021842a2bac02e88370022004a00ac40904c20d7c003400d96122f1c5c8824e8013002c004801500190026004801d84c22ccc16a4009802a004400485d115e200ac2d58231003a00842468199045900863c080a50efe05141b680570ee1007600485d115e200842488a150e35005600580090ba209ec0a6818f17160ba40e385aa8017002c10f80010316087c051800f043e00540308032802b097c0ce8adf012a2f64035400f884e00540998bcd001d005600a84d9179a10241318227033a00dc06e8042802b2ad400e800f027202ca007c40907da0fbc1bd84d9065a2b7c1134005843e002c01c8bad04a601740f2801509b202b40318005001e12941bc837700621192002c21f175a00e426c82530016079402e8015015a018c01e84af053e0b840028178807b2eb425484a7082208ac23180d907160b841794039975a087c10a800d0856002c0e581e5098e017400a819a802f203c3e980af106d003e215828916a90006015821515d60044007800b0396131c02e80010e461b14009c44f0075000601c802b001e002c0e584c70486017400a8001042a004c153803d03622bac00884af07e607645848197037a005c23087b100c60e3c5ba80c701ba2b3a01cc02b001e002c0e584c70486017400a8215000200f45758011076a00e40ec81970e6a1f2c0988491153d00e600587070da61c8c36284b7089e124455c83811599)) (q (ReplayFast.packedGroup 4 0x4007802f0a89001600e800080072ba400083c7001e000c0038215005e004c00d400380ae00065f981e70002067c0024001801a2bac018844f042a0044000803b00310006002803100020084012800b04a500062488031006a000400140058062001400f802d03ce0094129821f0052008c00640058012001400040098006124c013802f0012071410f8015002e099456240278006124c0188215045a151c57185b1175211d401383ff0b0d002610a8ae90021000e00480028037002400d403180120172017c00904d100b600487a4805300243b0402780121c5a010c0090e69007e00486fa80330024362401780121b7a00ac0090da5004e1fb8544801b002435a800d002600ac00181eb05aa1e1a009c0090026200c0ae8015000a005a00ac009001a004c401800303d61e1c0cf869b1589003600480131006003400a815d002f1e1c5388722802b002400a80131006223400683ff0f9604ec42e4013843e00240058a2100ba1c8c01a80010005002e12f8415001500360048015111a004c1fb800c802b002435a818e802700a400486b5158a0b54007c00900560f5a006c0d5000d000e57588710006003442c88930d3609144e685b903490036449819f001a1e0a001c00306ea003c3fe8409029a109c16b813303de2b14021801101ba) (ReplayFast.packedGroup 0 0x40158001151e001410a80030022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17393 : (runProg 6 (evenMask 217) (s17393,get4 s17393 0) p17393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h76 h78 h84 h87 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have good : Claims4 f s17393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5645 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z7032 u116 116),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u62 Z2365 62),(R Z4160 u84 84)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5833 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1638,(R (R Z7743 u28 28) u104 104),Z1638,Z1638⟩,Z2682,Z4566⟩,⟨⟨(R u76 Z574 76),Z6238,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1833,Z3382,(R Z5151 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6759 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2140,Z3691,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5683 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z7358 u28 28),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R u127 (R u107 Z2433 107) 127),Z4226⟩,⟨⟨(R u7 Z306 7),Z5974,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1701 65),(R (R Z7825 u104 104) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2952 121),Z4666⟩,⟨⟨(R u76 Z590 76),Z6354,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1874,Z3445,(R (R Z5185 u84 84) u115 115)⟩,⟨⟨(R u78 Z800 78),Z6806,(R u78 Z800 78),(R u78 Z800 78)⟩,(R u107 Z2222 107),Z3753,(R Z5459 u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5713 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1389 u123 123),(R Z7550 u116 116),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R Z2503 u128 128),Z4422⟩,⟨⟨(R u7 Z343 7),(R Z6062 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1752,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5068 u84 84) u115 115)⟩,⟨⟨(R u78 Z680 78),Z6478,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1945,Z3563,Z5241⟩,⟨⟨(R u26 Z875 26),(R (R Z6843 u28 28) u104 104),(R u26 Z875 26),(R u26 Z875 26)⟩,(R (R Z2266 u12 12) u43 43),Z3808,(R Z5494 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z7621 u116 116),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2596,Z4508⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z6150 u104 104),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,(R (R Z1814 u103 103) u115 115),Z3326,(R Z5127 u84 84)⟩,⟨⟨Z705,Z6638,Z705,Z705⟩,Z2052,Z3618,Z5266⟩,⟨⟨Z943,(R Z6874 u104 104),Z943,Z943⟩,Z2304,Z3874,Z5609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5657,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z7165 u104 104) u116 116),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,(R u126 (R u78 Z2384 78) 126),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5843 u115 115) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1655 u128 128),(R (R Z7757 u28 28) u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2743 u55 55) u61 61),Z4582⟩,⟨⟨(R u76 Z578 76),Z6258,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1837,Z3413,(R Z5165 u84 84)⟩,⟨⟨Z758,(R Z6769 u28 28),Z758,Z758⟩,(R Z2157 u58 58),Z3708,Z5433⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5689 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),(R Z7418 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2440 107),Z4248⟩,⟨⟨(R u71 Z318 71),Z5994,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1723,(R (R Z7844 u104 104) u116 116),Z1723,Z1723⟩,(R u121 Z2963 121),Z4686⟩,⟨⟨(R u76 Z594 76),Z6374,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1902,Z3470,Z5212⟩,⟨⟨(R u1 Z814 1),Z6811,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 Z2233 107),Z3762,Z5466⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5728 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1393 u123 123),Z7572,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2507,(R Z4452 u115 115)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z6082 u104 104),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,Z1758,(R (R Z3123 u116 116) u128 128),(R Z5091 u84 84)⟩,⟨⟨(R u78 Z690 78),(R Z6542 u28 28),(R u78 Z690 78),(R u78 Z690 78)⟩,(R (R Z1973 u104 104) u118 118),Z3569,Z5248⟩,⟨⟨(R u26 Z882 26),(R Z6854 u116 116),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u107 (R u76 Z2272 76) 107),Z3835,(R Z5501 u115 115)⟩⟩,⟨⟨⟨Z141,(R Z5770 u117 117),Z141,Z141⟩,⟨(R u29 Z1564 29),(R Z7645 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2612 u116 116) u118 118),Z4524⟩,⟨⟨(R Z514 u12 12),Z6174,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1821,Z3341,(R Z5132 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z6682 u104 104) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2056 u56 56),Z3637,(R Z5272 u115 115)⟩,⟨⟨Z973,(R Z6881 u116 116),Z973,Z973⟩,Z2336,Z3878,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5664,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1105 88),(R (R Z7255 u28 28) u116 116),(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R u126 Z2391 126),(R Z4182 u84 84)⟩,⟨⟨(R Z272 u14 14),(R Z5855 u115 115),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u1 Z1668 1),(R Z7780 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 Z2781 62),(R Z4632 u115 115)⟩,⟨⟨(R u76 Z582 76),Z6298,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1853,Z3422,(R Z5172 u84 84)⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z6783 u28 28),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,Z2173,Z3715,Z5447⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7484 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2461,Z4332⟩,⟨⟨(R u71 Z327 71),Z6014,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1730,(R u126 (R u121 Z2997 121) 126),(R Z4704 u115 115)⟩,⟨⟨(R u76 Z598 76),Z6390,(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R Z1923 u103 103) u117 117),Z3489,(R Z5217 u115 115)⟩,⟨⟨(R u65 Z845 65),Z6815,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u107 Z2240 107) u123 123),Z3780,Z5471⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5734 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z1439 76),(R Z7591 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2541 121),Z4474⟩,⟨⟨(R u1 Z396 1),Z6102,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1762,(R u126 Z3206 126),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u78 Z695 78),(R Z6558 u28 28),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u7 Z1981 7),Z3579,(R Z5253 u115 115)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6861 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u107 Z2276 107),Z3859,(R Z5594 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5777,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u127 Z1598 127),Z7654,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2668,(R Z4536 u115 115)⟩,⟨⟨(R Z519 u43 43),(R Z6194 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1825,Z3355,(R Z5138 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6726 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3645,Z5286⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z6992 u28 28),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,(R Z2346 u125 125),Z3947,Z5630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z7288 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2423 u43 43),Z4212⟩,⟨⟨(R u78 Z291 78),Z5958,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u65 Z1694 65),(R Z7801 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2939 57),Z4652⟩,⟨⟨(R u76 Z586 76),(R Z6330 u104 104),(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1868 u116 116),Z3428,(R (R Z5178 u84 84) u115 115)⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z6794,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,Z2185,Z3733,Z5454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5709,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z7502 u28 28),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R Z2477 u64 64),Z4344⟩,⟨⟨(R u7 Z336 7),Z6034,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1744,Z3071,(R Z5061 u84 84)⟩,⟨⟨(R u78 Z629 78),Z6434,(R u78 Z629 78),(R u78 Z629 78)⟩,Z1930,Z3505,Z5236⟩,⟨⟨(R u65 Z853 65),(R Z6839 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2254,Z3801,Z5488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z7595 u28 28) u116 116),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R Z2581 u58 58),Z4490⟩,⟨⟨(R u65 Z427 65),Z6118,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1787 u43 43),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5121 u84 84)⟩,⟨⟨(R u78 Z701 78),(R Z6610 u104 104),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u7 Z1992 7),Z3613,Z5260⟩,⟨⟨Z926,Z6866,Z926,Z926⟩,(R u76 Z2283 76),Z3864,Z5601⟩⟩,⟨⟨⟨Z194,Z5817,Z194,Z194⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7735 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2675,Z4558⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6218,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,Z1829,Z3373,(R (R Z5144 u84 84) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6746 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3663,(R Z5293 u115 115)⟩,⟨⟨(R u29 Z1032 29),(R (R Z6999 u28 28) u116 116),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u62 Z2354 62),(R Z4144 u84 84),(R Z5638 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5648 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z7097 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u126 Z2377 126),(R Z4162 u84 84)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5838 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1640 88),(R (R Z7749 u28 28) u104 104),(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2686,(R Z4570 u115 115)⟩,⟨⟨(R u76 Z575 76),Z6242,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1834,Z3385,(R (R Z5152 u84 84) u115 115)⟩,⟨⟨(R u71 Z748 71),(R Z6762 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2141,Z3692,Z5301⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5685,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R Z7360 u28 28) u116 116),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,(R u107 Z2434 107),Z4228⟩,⟨⟨(R u7 Z314 7),Z5978,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1704 65),(R Z7828 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2953 121),Z4668⟩,⟨⟨(R u76 Z591 76),(R Z6362 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1879,Z3446,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z6808 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u107 Z2224 107),Z3756,(R Z5460 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1390 u123 123),(R (R Z7559 u104 104) u116 116),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R (R Z2504 u104 104) u128 128),Z4432⟩,⟨⟨(R u71 Z361 71),Z6066,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1754,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u78 Z683 78),(R Z6486 u116 116),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1957,Z3564,(R Z5242 u115 115)⟩,⟨⟨Z877,(R Z6845 u28 28),Z877,Z877⟩,(R u107 Z2269 107),Z3823,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5766,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R (R Z7625 u104 104) u116 116),Z1553,Z1553⟩,(R (R Z2607 u116 116) u118 118),Z4514⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z6154,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,Z1818,Z3327,(R Z5128 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6646 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2053 u56 56),Z3619,Z5269⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R (R Z6876 u104 104) u116 116),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,Z2310,Z3875,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5658 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z7168 u116 116),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,(R u126 Z2386 126),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R Z268 u14 14),(R Z5845 u115 115),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1659,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1659,Z1659⟩,(R Z2744 u61 61),Z4584⟩,⟨⟨(R u76 Z579 76),Z6278,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1838,Z3415,(R Z5166 u84 84)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z6772,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,(R Z2159 u58 58),Z3710,Z5437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7469 u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u127 (R u107 Z2446 107) 127),Z4322⟩,⟨⟨(R u71 Z319 71),Z5998,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1724,(R (R Z7846 u104 104) u116 116),Z1724,Z1724⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4688⟩,⟨⟨(R u76 Z595 76),Z6378,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1919 u103 103),Z3471,Z5214⟩,⟨⟨(R u1 Z817 1),Z6812,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R u107 Z2236 107) u123 123),Z3763,Z5467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1426 76),(R Z7588 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u57 Z2509 57),Z4464⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z6086,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,Z1759,(R u62 Z3191 62),(R Z5092 u84 84)⟩,⟨⟨(R u78 Z691 78),(R Z6546 u28 28),(R u78 Z691 78),(R u78 Z691 78)⟩,(R (R Z1974 u104 104) u118 118),Z3570,Z5250⟩,⟨⟨Z887,Z6856,Z887,Z887⟩,(R u107 Z2273 107),Z3841,(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5772,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1585,(R Z7646 u28 28),Z1585,Z1585⟩,Z2616,Z4526⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6178,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1822,Z3351,(R (R Z5133 u84 84) u115 115)⟩,⟨⟨(R u7 Z716 7),Z6690,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2083,Z3641,(R Z5273 u117 117)⟩,⟨⟨Z974,(R Z6954 u104 104),Z974,Z974⟩,(R Z2342 u125 125),Z3879,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1114 88),(R Z7273 u104 104),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R u126 (R u78 Z2393 78) 126),(R Z4184 u84 84)⟩,⟨⟨(R u78 Z287 78),(R Z5858 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u1 Z1672 1),(R Z7792 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2789 62),Z4642⟩,⟨⟨(R u76 Z583 76),Z6302,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1859,Z3424,(R (R Z5173 u84 84) u115 115)⟩,⟨⟨(R u78 Z787 78),Z6786,(R u78 Z787 78),(R u78 Z787 78)⟩,Z2177,Z3725,(R Z5449 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5698 u115 115) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z7486 u116 116),Z1341,Z1341⟩,Z2463,Z4338⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z6018,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,Z1734,(R u57 Z3020 57),(R Z4714 u117 117)⟩,⟨⟨Z599,(R Z6394 u116 116),Z599,Z599⟩,Z1924,Z3498,(R Z5218 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6816 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R u107 Z2241 107) u123 123),Z3782,Z5481⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5736,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7592 u28 28) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2542 121),Z4482⟩,⟨⟨(R u1 Z398 1),Z6106,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1763,(R u126 Z3209 126),(R Z5100 u84 84)⟩,⟨⟨(R u78 Z696 78),(R (R Z6562 u28 28) u116 116),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u7 Z1984 7),Z3589,(R Z5254 u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6863,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u107 (R u76 Z2277 76) 107),Z3860,Z5596⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5779 u115 115) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z7676 u116 116),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,Z2669,(R Z4540 u117 117)⟩,⟨⟨(R u76 Z522 76),Z6198,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1826,Z3357,(R Z5141 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6729 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2115 121),Z3647,(R Z5288 u117 117)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z6993 u28 28),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,(R Z2347 u125 125),Z3966,Z5632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z7322 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2427 u43 43) u63 63),Z4216⟩,⟨⟨(R u78 Z293 78),Z5962,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u65 Z1695 65),(R Z7803 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2940 57),(R Z4654 u115 115)⟩,⟨⟨(R u76 Z587 76),Z6334,(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1869 u104 104) u116 116),Z3430,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z6796 u28 28),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,Z2187,Z3735,Z5456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1372,Z7506,Z1372,Z1372⟩,Z2481,(R Z4354 u117 117)⟩,⟨⟨(R u7 Z338 7),Z6042,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1746,Z3079,(R Z5063 u84 84)⟩,⟨⟨(R u78 Z632 78),Z6438,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1931,Z3512,Z5237⟩,⟨⟨Z859,(R Z6840 u28 28),Z859,Z859⟩,Z2256,Z3803,(R Z5489 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5745 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7607 u104 104),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R Z2582 u58 58),(R Z4494 u115 115)⟩,⟨⟨Z436,Z6122,Z436,Z436⟩,Z1788,Z3317,(R (R Z5122 u84 84) u115 115)⟩,⟨⟨(R u78 Z702 78),Z6614,(R u78 Z702 78),(R u78 Z702 78)⟩,Z2035,Z3614,Z5261⟩,⟨⟨Z930,(R Z6867 u116 116),Z930,Z930⟩,(R u76 Z2286 76),Z3866,Z5602⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z7737 u28 28),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z2676,Z4560⟩,⟨⟨Z531,Z6222,Z531,Z531⟩,Z1830,Z3375,(R Z5146 u84 84)⟩,⟨⟨(R u71 Z740 71),Z6751,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u121 Z2126 121),Z3675,(R Z5294 u117 117)⟩,⟨⟨(R u29 Z1038 29),(R Z7020 u116 116),(R u29 Z1038 29),(R u29 Z1038 29)⟩,(R u62 Z2356 62),(R Z4146 u84 84),(R Z5639 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z7153 u104 104),Z1076,Z1076⟩,(R u126 Z2380 126),(R Z4166 u84 84)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5839 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1643 88),(R (R Z7752 u28 28) u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R (R Z2740 u55 55) u61 61),(R Z4574 u117 117)⟩,⟨⟨(R u76 Z576 76),Z6246,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1835,Z3388,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6765,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2145,Z3696,(R Z5305 u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5687,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R Z7393 u116 116),(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,(R u127 Z2437 127),(R Z4236 u115 115)⟩,⟨⟨(R u7 Z315 7),Z5982,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1706,(R Z7830 u116 116),Z1706,Z1706⟩,(R u121 Z2961 121),(R Z4674 u115 115)⟩,⟨⟨(R u76 Z592 76),Z6366,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1893,Z3449,Z5210⟩,⟨⟨Z804,Z6809,Z804,Z804⟩,(R u107 Z2226 107),Z3757,Z5462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5725,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1391 u123 123),(R Z7562 u116 116),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2505 u104 104) u128 128),Z4442⟩,⟨⟨(R u71 Z362 71),Z6070,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1755,(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z5071 u84 84)⟩,⟨⟨(R u78 Z684 78),(R Z6534 u28 28),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1968,Z3566,(R Z5243 u117 117)⟩,⟨⟨(R u26 Z879 26),(R (R Z6846 u28 28) u116 116),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u107 Z2270 107),Z3830,Z5497⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5768,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1554 29),(R Z7628 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2608 u116 116) u118 118),Z4516⟩,⟨⟨(R u78 Z484 78),(R Z6162 u116 116),(R u78 Z484 78),(R u78 Z484 78)⟩,Z1819,Z3333,(R Z5130 u84 84)⟩,⟨⟨(R u7 Z710 7),Z6658,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2054 u56 56),Z3620,Z5270⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6878,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R Z2316 u61 61),Z3876,Z5611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5659 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1103 88),(R Z7217 u28 28),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u126 Z2388 126),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R Z269 u14 14),(R Z5848 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z7764 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2777 62),Z4622⟩,⟨⟨(R u76 Z580 76),(R Z6286 u116 116),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1846,Z3417,(R (R Z5167 u84 84) u115 115)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z6777 u116 116),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,(R Z2161 u58 58),Z3712,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5693 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7472 u116 116),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2454,Z4326⟩,⟨⟨(R u71 Z320 71),Z6002,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1726,(R Z7849 u116 116),Z1726,Z1726⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4696 u115 115) u117 117)⟩,⟨⟨(R u76 Z596 76),(R Z6382 u104 104),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1920 u103 103) u117 117),Z3472,Z5215⟩,⟨⟨(R u1 Z823 1),(R Z6813 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R u107 Z2238 107) u123 123),Z3776,(R Z5468 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,(R Z7589 u28 28),Z1427,Z1427⟩,(R u57 Z2512 57),Z4470⟩,⟨⟨(R u1 Z389 1),Z6090,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1760,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z5095 u84 84)⟩,⟨⟨(R u78 Z692 78),(R (R Z6550 u28 28) u104 104),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1975 u118 118),Z3572,Z5251⟩,⟨⟨Z897,(R Z6858 u104 104),Z897,Z897⟩,(R u107 Z2274 107),Z3854,Z5588⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5774 u115 115),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u127 Z1586 127),(R Z7648 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2623,Z4528⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6182,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,Z1823,Z3352,(R (R Z5134 u84 84) u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z6694 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2089 57),Z3642,Z5275⟩,⟨⟨Z980,(R Z6961 u28 28),Z980,Z980⟩,(R Z2344 u125 125),Z3881,Z5626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5667 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u118 118),(R Z7276 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 (R u78 Z2394 78) 126),Z4196⟩,⟨⟨(R u78 Z288 78),(R (R Z5864 u115 115) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u65 Z1689 65),(R Z7798 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2790 62),Z4644⟩,⟨⟨(R u76 Z584 76),(R Z6310 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,(R Z1866 u104 104),Z3425,(R (R Z5174 u84 84) u117 117)⟩,⟨⟨(R u78 Z788 78),(R Z6788 u104 104),(R u78 Z788 78),(R u78 Z788 78)⟩,Z2180,Z3727,(R Z5450 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5700 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1358,(R Z7491 u28 28),Z1358,Z1358⟩,Z2472,Z4340⟩,⟨⟨Z334,(R Z6022 u116 116),Z334,Z334⟩,Z1738,(R u57 Z3022 57),(R Z4716 u117 117)⟩,⟨⟨(R Z621 u14 14),(R Z6410 u28 28),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1925,Z3500,Z5220⟩,⟨⟨(R u65 Z849 65),(R Z6819 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2242,Z3783,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5738 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1461 29),(R Z7593 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2560,Z4486⟩,⟨⟨(R u65 Z418 65),Z6110,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1764,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5117 u84 84)⟩,⟨⟨(R u78 Z699 78),Z6586,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u7 Z1986 7),Z3591,Z5256⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6864 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u107 (R u76 Z2278 76) 107),Z3861,Z5598⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5781 u115 115),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1606,(R Z7683 u116 116),Z1606,Z1606⟩,Z2670,Z4546⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6202,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,Z1827,Z3359,(R Z5142 u84 84)⟩,⟨⟨(R u71 Z733 71),Z6741,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3649,Z5290⟩,⟨⟨Z1023,(R Z6995 u28 28),Z1023,Z1023⟩,Z2348,(R Z4124 u84 84),(R Z5634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5681,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1222 88),Z7326,(R u88 Z1222 88),(R u88 Z1222 88)⟩,(R u107 Z2428 107),Z4222⟩,⟨⟨Z296,Z5966,Z296,Z296⟩,⟨(R u65 Z1698 65),(R Z7808 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R Z4658 u117 117)⟩,⟨⟨(R u76 Z588 76),(R Z6342 u116 116),(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R Z1870 u104 104) u116 116),Z3441,(R Z5181 u84 84)⟩,⟨⟨(R u78 Z798 78),Z6799,(R u78 Z798 78),(R u78 Z798 78)⟩,(R u107 Z2219 107),Z3738,Z5457⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5711,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1373,(R (R Z7529 u28 28) u116 116),Z1373,Z1373⟩,Z2487,(R Z4356 u117 117)⟩,⟨⟨(R u7 Z339 7),Z6046,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1749,(R (R Z3092 u58 58) u64 64),(R Z5066 u84 84)⟩,⟨⟨(R Z651 u93 93),(R Z6442 u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1934,Z3519,Z5239⟩,⟨⟨Z864,(R Z6841 u28 28),Z864,Z864⟩,Z2259,Z3805,(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5748 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1541 126),(R Z7613 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2584 u58 58),(R Z4496 u115 115)⟩,⟨⟨Z440,(R Z6130 u28 28),Z440,Z440⟩,(R Z1791 u43 43),Z3319,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R u78 Z703 78),(R Z6622 u116 116),(R u78 Z703 78),(R u78 Z703 78)⟩,Z2041,Z3615,Z5262⟩,⟨⟨Z938,(R Z6869 u104 104),Z938,Z938⟩,(R u76 Z2288 76),Z3868,(R Z5603 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5823 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1634 88),(R Z7741 u28 28),(R u88 Z1634 88),(R u88 Z1634 88)⟩,Z2680,Z4562⟩,⟨⟨(R u107 Z535 107),(R Z6226 u116 116),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1831,Z3376,(R Z5149 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6754 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2128 121),Z3677,Z5296⟩,⟨⟨Z1046,Z7023,Z1046,Z1046⟩,(R u62 Z2360 62),(R Z4148 u84 84),Z5641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5655,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z7156 u116 116),Z1082,Z1082⟩,(R u126 Z2382 126),(R Z4168 u84 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1649 88),(R (R Z7754 u28 28) u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R (R Z2741 u55 55) u61 61),(R Z4576 u117 117)⟩,⟨⟨(R u76 Z577 76),(R Z6254 u28 28),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1836,Z3412,(R Z5155 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6766,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2151,Z3706,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5688 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),(R Z7413 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 (R u107 Z2439 107) 127),(R Z4240 u117 117)⟩,⟨⟨(R u7 Z317 7),(R Z5990 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1712,(R Z7838 u116 116),Z1712,Z1712⟩,(R u121 Z2962 121),(R Z4676 u115 115)⟩,⟨⟨(R u76 Z593 76),Z6370,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1894,Z3469,Z5211⟩,⟨⟨Z811,Z6810,Z811,Z811⟩,(R u107 Z2230 107),Z3760,Z5465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1392 u123 123),(R Z7568 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R Z2506 u104 104) u128 128),Z4444⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z6078,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1757,(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z5090 u84 84)⟩,⟨⟨(R u78 Z689 78),(R Z6538 u28 28),(R u78 Z689 78),(R u78 Z689 78)⟩,(R (R Z1971 u104 104) u118 118),Z3568,Z5245⟩,⟨⟨(R u26 Z881 26),Z6849,(R u26 Z881 26),(R u26 Z881 26)⟩,(R u107 Z2271 107),Z3833,(R (R Z5499 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5769 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u29 Z1556 29),(R Z7643 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2611 u118 118),Z4522⟩,⟨⟨Z493,Z6170,Z493,Z493⟩,Z1820,Z3339,(R Z5131 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z6674 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2055 u56 56),Z3635,Z5271⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z6879 u116 116),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,(R Z2318 u61 61),Z3877,(R Z5613 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1104 88),Z7232,(R u88 Z1104 88),(R u88 Z1104 88)⟩,(R u126 (R u78 Z2390 78) 126),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z270,(R (R Z5853 u115 115) u117 117),Z270,Z270⟩,⟨(R u1 Z1666 1),(R Z7777 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2780 62),Z4624⟩,⟨⟨(R u76 Z581 76),Z6294,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1848,Z3420,(R Z5170 u84 84)⟩,⟨⟨(R Z783 u12 12),Z6780,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2162 u58 58),Z3713,Z5444⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5694 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z7481 u104 104) u116 116),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2459,Z4328⟩,⟨⟨(R u71 Z324 71),(R Z6010 u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1729,(R u126 (R u121 Z2996 121) 126),(R Z4702 u115 115)⟩,⟨⟨(R u76 Z597 76),Z6386,(R u76 Z597 76),(R u76 Z597 76)⟩,(R (R Z1921 u103 103) u117 117),Z3475,Z5216⟩,⟨⟨(R u65 Z840 65),Z6814,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u107 Z2239 107) u123 123),Z3778,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5733 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1430 76),(R Z7590 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2518 57),Z4472⟩,⟨⟨(R u1 Z392 1),(R Z6094 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1761,(R u126 Z3205 126),(R (R Z5097 u84 84) u115 115)⟩,⟨⟨(R u78 Z693 78),(R Z6554 u28 28),(R u78 Z693 78),(R u78 Z693 78)⟩,(R (R Z1976 u104 104) u118 118),Z3574,Z5252⟩,⟨⟨Z909,Z6859,Z909,Z909⟩,(R u107 (R u76 Z2275 76) 107),Z3858,Z5591⟩⟩,⟨⟨⟨Z164,(R Z5775 u117 117),Z164,Z164⟩,⟨(R u127 Z1589 127),(R (R Z7650 u28 28) u116 116),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2635 u55 55),Z4530⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6186,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,Z1824,Z3353,(R Z5136 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z6721 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2105 u43 43),Z3644,Z5285⟩,⟨⟨Z986,(R Z6966 u104 104),Z986,Z986⟩,(R Z2345 u125 125),Z3931,(R Z5628 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5668 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R (R Z7285 u104 104) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z4206⟩,⟨⟨(R u78 Z290 78),Z5954,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u65 Z1692 65),Z7799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2792 62),Z4650⟩,⟨⟨(R u76 Z585 76),Z6314,(R u76 Z585 76),(R u76 Z585 76)⟩,(R (R Z1867 u104 104) u116 116),Z3427,(R Z5176 u84 84)⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z6791 u116 116),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,Z2183,Z3729,Z5452⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5703 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z7496 u104 104),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R Z2475 u64 64),Z4342⟩,⟨⟨(R u7 Z335 7),Z6030,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1741,(R u57 Z3033 57),(R Z5058 u84 84)⟩,⟨⟨(R u78 Z626 78),Z6422,(R u78 Z626 78),(R u78 Z626 78)⟩,Z1928,Z3503,Z5235⟩,⟨⟨(R u65 Z851 65),Z6822,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2253,Z3789,Z5486⟩⟩,⟨⟨⟨Z88,(R Z5739 u117 117),Z88,Z88⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7594 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,Z2576,Z4488⟩,⟨⟨(R u65 Z424 65),Z6114,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1768,(R u127 (R u119 Z3257 119) 127),(R Z5120 u84 84)⟩,⟨⟨(R u78 Z700 78),(R Z6594 u116 116),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u7 Z1990 7),Z3593,Z5258⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6865,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u76 Z2281 76),Z3862,Z5600⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5784 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7734 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2674,Z4548⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z6210,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,Z1828,Z3372,(R (R Z5143 u84 84) u115 115)⟩,⟨⟨(R u71 Z736 71),(R Z6743 u104 104),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3651,Z5292⟩,⟨⟨Z1030,(R (R Z6996 u28 28) u104 104),Z1030,Z1030⟩,(R u62 Z2351 62),(R Z4142 u84 84),Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5682 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z7355 u28 28),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,(R u127 Z2430 127),Z4224⟩,⟨⟨(R u7 Z304 7),Z5970,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1700 65),(R Z7823 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4660 u117 117)⟩,⟨⟨(R u76 Z589 76),Z6350,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1871,Z3443,(R (R (R Z5183 u84 84) u115 115) u117 117)⟩,⟨⟨(R u78 Z799 78),(R Z6801 u104 104),(R u78 Z799 78),(R u78 Z799 78)⟩,(R u107 Z2220 107),Z3752,Z5458⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5712 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,Z7532,Z1375,Z1375⟩,(R (R Z2501 u104 104) u128 128),Z4364⟩,⟨⟨(R u7 Z341 7),Z6050,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1750,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5067 u84 84)⟩,⟨⟨(R u78 Z679 78),(R Z6454 u28 28),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1937,Z3531,Z5240⟩,⟨⟨(R u26 Z873 26),(R Z6842 u28 28),(R u26 Z873 26),(R u26 Z873 26)⟩,(R (R Z2264 u12 12) u43 43),Z3806,Z5492⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z7616 u116 116),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2585 u58 58),Z4506⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z6134,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,(R u107 Z1793 107),Z3322,(R Z5125 u84 84)⟩,⟨⟨(R u78 Z704 78),(R Z6634 u104 104),(R u78 Z704 78),(R u78 Z704 78)⟩,Z2048,Z3616,(R Z5264 u117 117)⟩,⟨⟨Z940,(R Z6872 u116 116),Z940,Z940⟩,Z2295,Z3873,(R Z5604 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1637 88),(R Z7742 u28 28),(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2681,Z4564⟩,⟨⟨(R u76 Z573 76),Z6234,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1832,Z3380,(R Z5150 u84 84)⟩,⟨⟨(R u71 Z745 71),Z6757,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2136,Z3689,(R Z5298 u115 115)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z7029 u104 104) u116 116),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u62 Z2362 62),(R Z4150 u84 84),(R (R Z5643 u115 115) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17393 ok17393)
