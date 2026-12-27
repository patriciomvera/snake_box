import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s13384 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 4094124077) (lf 3440973) (lf 8043699252721969889338)) (node (lf 1695919) (lf 1495239061920104460) (lf 92368305307688) (lf 7674566187574735667212)) (node (lf 2080595991) (lf 15034163412) (lf 94569274638376) (lf 2080595991)) (node (lf 129204227498147) (lf 16175177901) (lf 12885491776) (lf 129204227498147))) (node (node (lf 872488965) (lf 12953452704) (lf 3440993) (lf 112158239719496)) (node (lf 14295474325) (lf 7449731147) (lf 14228185172) (lf 1044953870872805398)) (node (lf 123708011454621) (lf 14832804045) (lf 918826688061177896) (lf 123708011454621)) (node (lf 97318390292645) (lf 1007699) (lf 819272) (lf 97318390292645))) (node (node (lf 1237127) (lf 116561924366468) (lf 3375473) (lf 1053954471044661324)) (node (lf 118757994446984) (lf 123159329751244) (lf 9328836662) (lf 1044942876830105638)) (node (lf 92370051022980) (lf 123709823778976) (lf 11543707692) (lf 92370051022980)) (node (lf 1433771) (lf 3195139) (lf 14227914836) (lf 1433771))) (node (node (lf 80999653353768227677749252) (lf 58829979607107) (lf 3473785) (lf 792710508083281932)) (node (lf 18143888236557) (lf 52232641470487) (lf 94568469331996) (lf 1044949476047454278)) (node (lf 3288670217) (lf 1908904) (lf 15033172022) (lf 3288670217)) (node (lf 1080969475564880044) (lf 3211553) (lf 983140) (lf 1080969475564880044)))) (node (node (node (lf 1335429) (lf 4094009373) (lf 3424597) (lf 954865383637680186)) (node (lf 3288473609) (lf 130306155323595) (lf 1053934681110429736) (lf 7231889365801174908940)) (node (lf 1302683) (lf 12765696388194831515674) (lf 11274879016) (lf 1302683)) (node (lf 6862972516324592599178) (lf 62129856929871) (lf 119859653066816) (lf 6862972516324592599178))) (node (node (lf 9463472261) (lf 55530236715075) (lf 3375461) (lf 116556286296136)) (node (lf 10256632915856606773254) (lf 1712209) (lf 14630871130) (lf 1044942876024799258)) (node (lf 2886000675) (lf 53332690034775) (lf 918826689671823400) (lf 2886000675)) (node (lf 792728653582860428) (lf 991349) (lf 983112) (lf 792728653582860428))) (node (node (lf 9740061023700435124228) (lf 13826056326) (lf 3482023) (lf 116556286312532)) (node (lf 50031738724379) (lf 5839167571) (lf 9060401224) (lf 127554489794598)) (node (lf 88858040197222780681601030) (lf 7181475939) (lf 954857687056285740) (lf 88858040197222780681601030)) (node (lf 62126769446957) (lf 3383707) (lf 819286) (lf 62126769446957))) (node (node (lf 918820095354028164) (lf 129207314784459) (lf 3375485) (lf 127554489901094)) (node (lf 18143888187405) (lf 1777753) (lf 105563585773596) (lf 18143888187405)) (node (lf 792726454291169416) (lf 13355992209000575549482) (lf 16107044918) (lf 792726454291169416)) (node (lf 4362526761) (lf 3244331) (lf 15704457322) (lf 4362526761)))) (node (node (node (lf 1597575) (lf 1532079) (lf 3424599) (lf 1053944574500438074)) (node (lf 10403094675) (lf 121510062301325) (lf 1138742) (lf 1044942875085275148)) (node (lf 10625612834976808796176) (lf 120960977551514) (lf 123156577386536) (lf 10625612834976808796176)) (node (lf 1417261) (lf 202317723467824) (lf 128655746220096) (lf 1417261))) (node (node (lf 11074117765) (lf 55530236715013) (lf 3506533) (lf 8053882952)) (node (lf 14563860617) (lf 62128917192781) (lf 1106022) (lf 1044926384021225508)) (node (lf 1351717) (lf 1585320401457315920) (lf 105564659515436) (lf 1351717)) (node (lf 1062946280693858444) (lf 1007723) (lf 13691027532) (lf 1062946280693858444))) (node (node (lf 221195) (lf 48933703852103) (lf 3424627) (lf 116556286427220)) (node (lf 120409073885339) (lf 12544308436063486623764) (lf 981901276328181844) (lf 1044942877501194288)) (node (lf 95668720124038) (lf 1603345245797105732) (lf 1080958476622889004) (lf 95668720124038)) (node (lf 132503030849709) (lf 3162383) (lf 128657491050586) (lf 132503030849709))) (node (node (lf 253969) (lf 129207314768067) (lf 3473789) (lf 1044931879700398088)) (node (lf 88521223397525) (lf 53332287348809) (lf 10469687324) (lf 88521223397525)) (node (lf 1044931881915957384) (lf 15839617194) (lf 112162668904506) (lf 1044931881915957384)) (node (lf 1531963) (lf 3473723) (lf 123151745351734) (lf 1531963)))) (node (node (node (lf 1335443) (lf 35738221944865) (lf 3440987) (lf 8634058116775067467840)) (node (lf 10537312403) (lf 8707854107422429315212) (lf 12885426187) (lf 1044949472692011028)) (node (lf 106113677910173) (lf 14832853149) (lf 92364748537896) (lf 106113677910173)) (node (lf 33538124898341) (lf 132506990543024) (lf 14227767368) (lf 33538124898341))) (node (node (lf 73735) (lf 954875284410613892) (lf 3441003) (lf 954875279242330188)) (node (lf 14563942537) (lf 123709085573325) (lf 16107233392) (lf 1044949473765752868)) (node (lf 10773096719422698307588) (lf 123709890896033) (lf 119858310889516) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 958525) (lf 13691191372) (lf 7449468967))) (node (node (lf 1400971) (lf 12101460473106039095364) (lf 3375481) (lf 123153356161110)) (node (lf 8043618172539944263818) (lf 120960776315028) (lf 1080983766665396314) (lf 1044949475913236548)) (node (lf 2751782921) (lf 61029808136231) (lf 13690830902) (lf 2751782921)) (node (lf 132503030833321) (lf 3277079) (lf 15033368672) (lf 132503030833321))) (node (node (lf 1433735) (lf 8634058123378647646346) (lf 10470121500) (lf 7969660049559096819724)) (node (lf 990879889489084556) (lf 66526963769429) (lf 10469818396) (lf 990879889489084556)) (node (lf 58827831877675) (lf 16175177963) (lf 12483067962) (lf 58827831877675)) (node (lf 94905178115550791936065562) (lf 3547567) (lf 123153356161078) (lf 94905178115550791936065562))))) (node (node (node (node (lf 1106053) (lf 4094124061) (lf 3490125) (lf 918836586618650682)) (node (lf 927837191354269830) (lf 1495237412451287052) (lf 954855489039663144) (lf 7969714092754625363980)) (node (lf 10805829787) (lf 1794139) (lf 11274731560) (lf 10805829787)) (node (lf 129205167038635) (lf 15906480301) (lf 112163071557696) (lf 129205167038635))) (node (node (lf 2483101701) (lf 13624713411) (lf 3473761) (lf 116554004594760)) (node (lf 14295408773) (lf 14027448523) (lf 14228217940) (lf 82470754828310)) (node (lf 15101075617) (lf 14832803997) (lf 954855485617012776) (lf 15101075617)) (node (lf 97318390243469) (lf 811091) (lf 835656) (lf 97318390243469))) (node (node (lf 1368199) (lf 56630687899719) (lf 3408241) (lf 1080976068808933452)) (node (lf 118757994430600) (lf 131955422773452) (lf 119856096297014) (lf 891803991993270310)) (node (lf 94569074278532) (lf 123709555343520) (lf 864785694508711980) (lf 94569074278532)) (node (lf 1433767) (lf 3416479) (lf 128657088397396) (lf 1433767))) (node (node (lf 81000834017446539126980612) (lf 120410416455883) (lf 3506553) (lf 792710508485935116)) (node (lf 33537319477275) (lf 12617996333166656897094) (lf 774704905868115996) (lf 1044953874094030918)) (node (lf 97318121824393) (lf 16108036264) (lf 819254) (lf 97318121824393)) (node (lf 3959873587) (lf 3244321) (lf 15704342630) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1581243) (lf 3473749) (lf 102262635151418)) (node (lf 3288604689) (lf 114912724082829) (lf 1080956278874701864) (lf 1044928581433901068)) (node (lf 1302679) (lf 14765744330) (lf 112161460944936) (lf 1302679)) (node (lf 8633859947400709554314) (lf 62129856929839) (lf 123158187999296) (lf 8633859947400709554314))) (node (node (lf 10000343173) (lf 46734412161093) (lf 3391845) (lf 119852807929928)) (node (lf 10256777031044682629126) (lf 62127843434569) (lf 15033491552) (lf 1044953871141240858)) (node (lf 11208532131) (lf 53332690001999) (lf 954855486690852904) (lf 11208532131)) (node (lf 1062946280693907620) (lf 958565) (lf 116561923440716) (lf 1062946280693907620))) (node (node (lf 92368171745412) (lf 44535120453701) (lf 3506545) (lf 981901275053113428)) (node (lf 120407194837147) (lf 6107603027) (lf 119856096297032) (lf 1044931881982099498)) (node (lf 88859811120685952419553286) (lf 6778806339) (lf 981879284820557868) (lf 88859811120685952419553286)) (node (lf 62125695639569) (lf 3227913) (lf 15704342614) (lf 62125695639569))) (node (node (lf 918828891447050372) (lf 120410416439491) (lf 3391869) (lf 936857581996605510)) (node (lf 10478020867438799962132) (lf 53332287348821) (lf 10469572636) (lf 10478020867438799962132)) (node (lf 1044931881915957412) (lf 13355992207350703931434) (lf 983094) (lf 1044931881915957412)) (node (lf 8120705079) (lf 3178801) (lf 16107110512) (lf 8120705079)))) (node (node (node (lf 1204363) (lf 1532063) (lf 3490135) (lf 105558888218688)) (node (lf 10403111059) (lf 130305886822541) (lf 12483387450) (lf 7969687075554907602964)) (node (lf 10625756967207516225564) (lf 15101305051) (lf 11275108392) (lf 10625756967207516225564)) (node (lf 26941055131685) (lf 132507057856721) (lf 131954281152576) (lf 26941055131685))) (node (node (lf 13221601413) (lf 55531042086981) (lf 3457383) (lf 131949449314376)) (node (lf 10805747849) (lf 62127843418129) (lf 15704342535) (lf 1044928583044513828)) (node (lf 55528357404707) (lf 1585320401457315872) (lf 11543314476) (lf 55528357404707)) (node (lf 3288719403) (lf 1007707) (lf 13691043916) (lf 3288719403))) (node (node (lf 352267) (lf 44535120453641) (lf 3473779) (lf 1053958869091172436)) (node (lf 120409073868947) (lf 12544308434414017740820) (lf 119855827943514) (lf 1044949474571059248)) (node (lf 1384489) (lf 1603345245797105700) (lf 12482723894) (lf 1384489)) (node (lf 106114751783081) (lf 3211535) (lf 14630715482) (lf 106114751783081))) (node (node (lf 81605370723245044590002182) (lf 8043708269824413548682) (lf 3506557) (lf 1044942874816839688)) (node (lf 121506572230797) (lf 66526963769431) (lf 119857237147676) (lf 121506572230797)) (node (lf 1044931881915941000) (lf 129758144315562) (lf 116560715481146) (lf 1044931881915941000)) (node (lf 33539064487963) (lf 3506491) (lf 112158239719478) (lf 33539064487963)))) (node (node (node (lf 1597587) (lf 4362477601) (lf 3473755) (lf 981890279936835648)) (node (lf 14295408787) (lf 8707854109071898083468) (lf 12886040640) (lf 1044942875756363798)) (node (lf 15100813471) (lf 15101305045) (lf 1008898681950617640) (lf 15100813471)) (node (lf 24741897609229) (lf 958563) (lf 704584) (lf 24741897609229))) (node (node (lf 188423) (lf 112163408068740) (lf 3457387) (lf 981896877006602316)) (node (lf 87970997764232) (lf 132505178595533) (lf 1106040) (lf 1044928583178731558)) (node (lf 95119098552483) (lf 123709622460577) (lf 123156845821996) (lf 95119098552483)) (node (lf 11879702699) (lf 208915397509180) (lf 14227783764) (lf 11879702699))) (node (node (lf 1663115) (lf 1663051) (lf 3408249) (lf 1053962167626055770)) (node (lf 8043618172539877081226) (lf 120960574849172) (lf 131950455947364) (lf 1044953873959813188)) (node (lf 3288670245) (lf 1612345298024710182) (lf 14227767350) (lf 3288670245)) (node (lf 132504104607917) (lf 3473693) (lf 835684) (lf 132504104607917))) (node (node (lf 1695879) (lf 8634058124478159274122) (lf 85771235688476) (lf 7231799293808627335180)) (node (lf 990878240020267148) (lf 66526426865737) (lf 128653330300956) (lf 990878240020267148)) (node (lf 58827831894059) (lf 15906726093) (lf 12483084346) (lf 58827831894059)) (node (lf 12550758555) (lf 3490121) (lf 954865381221662778) (lf 12550758555))))) (node (node (node (node (lf 1138821) (lf 4362575917) (lf 3375445) (lf 8043735281518988918842)) (node (lf 2214731789) (lf 1495239061920055308) (lf 92368037134376) (lf 1044925282898968588)) (node (lf 1319071) (lf 12765696389844703002698) (lf 102265856147496) (lf 1319071)) (node (lf 129204361715875) (lf 1080994218401956012) (lf 116561118134336) (lf 129204361715875))) (node (node (lf 2483134469) (lf 13624729795) (lf 3490145) (lf 1008922871206674504)) (node (lf 117108525670533) (lf 14027448519) (lf 1106006) (lf 127553416052758)) (node (lf 1008911880453079196) (lf 14832738461) (lf 92365688209448) (lf 1008911880453079196)) (node (lf 130304007577741) (lf 811059) (lf 15704342600) (lf 130304007577741))) (node (node (lf 1630343) (lf 113263053914246) (lf 3441009) (lf 1008922871206690900)) (node (lf 1269787) (lf 1080987069898670284) (lf 131950724382774) (lf 1044953871946547238)) (node (lf 94569275629700) (lf 1013430876934635680) (lf 7822338316140471222316) (lf 94569275629700)) (node (lf 1450033) (lf 3482023) (lf 14228062292) (lf 1450033))) (node (node (lf 112711552966797) (lf 129206509478091) (lf 3187075) (lf 127552745070604)) (node (lf 15944730714125) (lf 12617996333166656897046) (lf 10469425180) (lf 1044953874765119568)) (node (lf 97318121808009) (lf 1925227) (lf 835638) (lf 97318121808009)) (node (lf 3691405335) (lf 3227941) (lf 983142) (lf 3691405335)))) (node (node (node (lf 1204359) (lf 1581231) (lf 3490133) (lf 8265123232001670463546)) (node (lf 1812127763) (lf 121509793849485) (lf 11543863340) (lf 1044931879968833548)) (node (lf 1318945) (lf 14765744282) (lf 116559507521576) (lf 1318945)) (node (lf 8633913991695816810634) (lf 202317723713616) (lf 12885721152) (lf 8633913991695816810634))) (node (node (lf 11074084997) (lf 55530505183301) (lf 3424613) (lf 123151745466440)) (node (lf 86871553228934) (lf 53331750395977) (lf 15033524320) (lf 1044926383752790048)) (node (lf 11476967587) (lf 53332690001951) (lf 11543167020) (lf 11476967587)) (node (lf 1062946280693907596) (lf 958549) (lf 119860458373196) (lf 1062946280693907596))) (node (node (lf 1138699) (lf 48933166964805) (lf 3359091) (lf 1008922871475208276)) (node (lf 102814874558611) (lf 6107619411) (lf 128652189450312) (lf 1044949474168406058)) (node (lf 783718705347707014) (lf 6778806307) (lf 1008900882584829996) (lf 783718705347707014)) (node (lf 91880723694654925561987088) (lf 3178765) (lf 983126) (lf 91880723694654925561987088))) (node (node (lf 918828892453707914) (lf 129206509461699) (lf 3416479) (lf 972891876573773904)) (node (lf 10478020867438799962124) (lf 48934106603593) (lf 112160655638556) (lf 10478020867438799962124)) (node (lf 8560081976655523119240) (lf 130307900137643) (lf 105565599039546) (lf 8560081976655523119240)) (node (lf 8120623145) (lf 3359035) (lf 105558888153142) (lf 8120623145)))) (node (node (node (lf 1335435) (lf 105565599940766) (lf 3359067) (lf 1008911876090298432)) (node (lf 84672462880915) (lf 8707854109071898132676) (lf 12885426183) (lf 7969714097152671875092)) (node (lf 10625756967207516225552) (lf 14832853205) (lf 131952670539816) (lf 10625756967207516225552)) (node (lf 33538393350187) (lf 132506990739664) (lf 12885884992) (lf 33538393350187))) (node (node (lf 13221666949) (lf 117111747289283) (lf 3359083) (lf 8634031101774372962380)) (node (lf 14563942549) (lf 62128917192777) (lf 15704580202) (lf 1044931881579446308)) (node (lf 55528357437477) (lf 1585320401054597152) (lf 112161729380396) (lf 55528357437477)) (node (lf 7449485359) (lf 1007675) (lf 128656551526476) (lf 7449485359))) (node (node (lf 1155211) (lf 48933703852101) (lf 3506547) (lf 119854821228630)) (node (lf 6862900449933387776138) (lf 12544308436063486509076) (lf 119856096378970) (lf 7969885260326791331908)) (node (lf 2751782949) (lf 13134604253569890156580) (lf 12885426230) (lf 2751782949)) (node (lf 132504104607919) (lf 3244303) (lf 15033204832) (lf 132504104607919))) (node (node (lf 1302667) (lf 8634004080183119200394) (lf 3539325) (lf 1044943974328483848)) (node (lf 720662262378037388) (lf 66526426882121) (lf 123155772080156) (lf 720662262378037388)) (node (lf 1400875) (lf 129758144315562) (lf 119859250413626) (lf 1400875)) (node (lf 11585104750433446281258) (lf 3522875) (lf 116556286296118) (lf 11585104750433446281258)))) (node (node (node (lf 1597603) (lf 1441187618913386528) (lf 3490139) (lf 1053947873974894656)) (node (lf 117108525670547) (lf 1695823) (lf 1105992) (lf 7674737329858134196246)) (node (lf 12953329821) (lf 15101305037) (lf 864783493203755048) (lf 12953329821)) (node (lf 33538393350181) (lf 958547) (lf 14630469704) (lf 33538393350181))) (node (node (lf 319495) (lf 116561454579844) (lf 3506539) (lf 1008918474770874444)) (node (lf 118757994446996) (lf 132506252353743) (lf 1138808) (lf 1044931881713664038)) (node (lf 95119098552453) (lf 123709823844560) (lf 11543543852) (lf 95119098552453)) (node (lf 1450159) (lf 1941725) (lf 119860995244116) (lf 1450159))) (node (node (lf 1155085) (lf 58829979623499) (lf 3424633) (lf 1080987063925211232)) (node (lf 1286173) (lf 990910679573102740) (lf 131950724448368) (lf 972885279034245188)) (node (lf 26940786647049) (lf 1966313) (lf 704566) (lf 26940786647049)) (node (lf 132504104607913) (lf 3490077) (lf 15704342628) (lf 132504104607913))) (node (node (lf 1433759) (lf 44535388921925) (lf 954848892238331932) (lf 7231817308207136849932)) (node (lf 990879889489035404) (lf 66526963769417) (lf 131951865233436) (lf 990879889489035404)) (node (lf 90068884478223274941366282) (lf 15906726061) (lf 128655343566906) (lf 90068884478223274941366282)) (node (lf 12550750362) (lf 3375437) (lf 1008908577555415098) (lf 12550750362))))) (node (node (node (node (lf 1204357) (lf 4362575901) (lf 3391829) (lf 8265096210403906191418)) (node (lf 2214731785) (lf 121510062301387) (lf 92368305700904) (lf 1044926382410612748)) (node (lf 10671579287) (lf 12765696389844703002650) (lf 105564391079976) (lf 10671579287)) (node (lf 129205167022243) (lf 62129856929895) (lf 12885606464) (lf 129205167022243))) (node (node (lf 2483200005) (lf 1613893) (lf 3514795) (lf 1080980466318344264)) (node (lf 954848892909928580) (lf 13893198023) (lf 14630838362) (lf 7969714100451206758426)) (node (lf 2885984291) (lf 8265136760400524181660) (lf 7822338313941447966760) (lf 2885984291)) (node (lf 130303739076749) (lf 13651140117477859147826) (lf 16107044936) (lf 130303739076749))) (node (node (lf 1122313) (lf 13356253318) (lf 3457393) (lf 116554944135252)) (node (lf 32437673631771) (lf 131956429430988) (lf 112159514787912) (lf 127554489663526)) (node (lf 56628540153895) (lf 6913040483) (lf 918828890037256236) (lf 56628540153895)) (node (lf 62125695688745) (lf 3514795) (lf 15033172054) (lf 62125695688745))) (node (node (lf 774704907278172292) (lf 129206375243971) (lf 3219847) (lf 127554489851942)) (node (lf 33537051025429) (lf 12617969311018801217558) (lf 102265050841116) (lf 33537051025429)) (node (lf 128104984289417) (lf 13355992209000575549514) (lf 15704342582) (lf 128104984289417)) (node (lf 3691307031) (lf 3260711) (lf 131957099724906) (lf 3691307031)))) (node (node (node (lf 1335431) (lf 1581215) (lf 3359063) (lf 981886980059775034)) (node (lf 10134659219) (lf 130306155323589) (lf 1105974) (lf 7453367388276404027404)) (node (lf 53330676293661) (lf 120960977551514) (lf 11274993704) (lf 53330676293661)) (node (lf 8633913991695749628042) (lf 202317723713584) (lf 12885737536) (lf 8633913991695749628042))) (node (node (lf 10000375941) (lf 55531042054213) (lf 3457381) (lf 123153356161096)) (node (lf 14563942551) (lf 62127843418185) (lf 1106020) (lf 1044942876427452448)) (node (lf 11476983971) (lf 1843297) (lf 102266124582956) (lf 11476983971)) (node (lf 1062944631225090188) (lf 206716307144792) (lf 123158993305676) (lf 1062944631225090188))) (node (node (lf 106507) (lf 40136939708425) (lf 3391859) (lf 1008922872817385556)) (node (lf 120407060603027) (lf 12544308436063486623812) (lf 116557561380948) (lf 1044953872214982698)) (node (lf 95668787273862) (lf 7181492323) (lf 1053936878858616876) (lf 95668787273862)) (node (lf 106114751783085) (lf 3195149) (lf 14630551642) (lf 106114751783085))) (node (node (lf 7527046286980775231620) (lf 129207314800843) (lf 3441021) (lf 1044926382142177288)) (node (lf 10478020865789331144716) (lf 66526426882133) (lf 116558702215196) (lf 10478020865789331144716)) (node (lf 1044928033423917192) (lf 15839617226) (lf 12482838586) (lf 1044928033423917192)) (node (lf 8120705065) (lf 3391803) (lf 1008911876090232886) (lf 8120705065)))) (node (node (node (lf 1597579) (lf 1581121) (lf 3391835) (lf 1008911876090413120)) (node (lf 1220629) (lf 8707854109071898132620) (lf 12886007872) (lf 1044926382947483668)) (node (lf 10625756967207516209168) (lf 14832853197) (lf 11275272232) (lf 10625756967207516209168)) (node (lf 26941055131661) (lf 132506990739632) (lf 13690830920) (lf 26941055131661))) (node (node (lf 13221798021) (lf 116561924366530) (lf 3391851) (lf 8855392030659290234956)) (node (lf 14563844233) (lf 62128917192721) (lf 15704342539) (lf 1044942876695887908)) (node (lf 55528357404677) (lf 123709890961617) (lf 116559775957036) (lf 55528357404677)) (node (lf 3154468903) (lf 1007677) (lf 131955086458956) (lf 3154468903))) (node (node (lf 1269899) (lf 44535120437257) (lf 3252619) (lf 123152013983830)) (node (lf 8043492070650799079562) (lf 120960776315076) (lf 1053962168901124186) (lf 1044943978355015748)) (node (lf 3288670247) (lf 1603345245796859940) (lf 589878) (lf 3288670247)) (node (lf 106114751766697) (lf 3227927) (lf 128657893703776) (lf 106114751766697))) (node (node (lf 1433739) (lf 8634058124478226456714) (lf 3383707) (lf 1044949471886704648)) (node (lf 990879889489084564) (lf 53332287332425) (lf 10469802012) (lf 990879889489084564)) (node (lf 32438747504683) (lf 15772237994) (lf 123157785346106) (lf 32438747504683)) (node (lf 11585104750433446281242) (lf 3522881) (lf 8053768246) (lf 11585104750433446281242)))) (node (node (node (lf 7158066364012550996100) (lf 12953460897) (lf 3408225) (lf 1080976068271767624)) (node (lf 10537312389) (lf 5436465227) (lf 13691314252) (lf 891795195900248086)) (node (lf 15100813469) (lf 15101304989) (lf 8265006128515753967656) (lf 15100813469)) (node (lf 26941055082509) (lf 1007715) (lf 15033172040) (lf 26941055082509))) (node (node (lf 1122439) (lf 954875284410613892) (lf 3285391) (lf 112158239916108)) (node (lf 118757323341960) (lf 132506252353741) (lf 116557561364534) (lf 7969876236634862157862)) (node (lf 94569275629730) (lf 123709823844512) (lf 128654404042796) (lf 94569275629730)) (node (lf 11745452199) (lf 1933532) (lf 14227898452) (lf 11745452199))) (node (node (lf 42334217805837) (lf 58829979639883) (lf 3449251) (lf 936823497136144392)) (node (lf 18143888236565) (lf 52232641470535) (lf 92369446043676) (lf 127556503060548)) (node (lf 2751766537) (lf 16108036264) (lf 14630469686) (lf 2751766537)) (node (lf 1080961229026328744) (lf 3178785) (lf 16107044964) (lf 1080961229026328744))) (node (node (lf 1695903) (lf 1495239061920104516) (lf 1053928084040663068) (lf 7969687071156861091852)) (node (lf 6375612447) (lf 15101272277) (lf 10469965852) (lf 6375612447)) (node (lf 102816082665643) (lf 16175177933) (lf 12483231802) (lf 102816082665643)) (node (lf 4362575931) (lf 3391821) (lf 7822338323837052616762) (lf 4362575931))))))
set_option maxRecDepth 524288 in
private def p13384 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8041da86f908b60eec1fa81e30eae07dc06483af05fa132a3b0c48d0ebf0be410083a9076a1c023aec3790e911d6e1da845285330c4c26b423d847a0a623a8c05500b2076c3a8471180aa015c38844d780b6015c187447f89ae11fa388c31f024203e2251c201076a0ea425684a30e2212a23acc2cb05a11d5e02d8057062a0c423aac25d06cd1d4e22783c507190dd61be83748ea30e040d643f188760fc23a7c44f085e0d423a6c1350e6901d621d8354802701d400980ac8e970d241a940a9876a080405444d78192135a3a4c05b00b20dca392c3b50151012e0258220878f0f1c168471185f20b2c341c711087d14ae39282ce8a4f0ea41d7845b08561be41cf835281cb03943414523806601aa0fdc52b0a4e08b429140a982f202a20ddc51f05e60ca420b841f0665068608481fb01a904b60dd81a1025a0622338c105037a087c10a41598e9219c40ac86bc8e93055c0b0866e82970d240a547438e86020c02b81fc8e8f0f142304745837a08523a1c0590382020a3a0c37b06e101ce01d80728127041c04980ac8e7f04240fd81c104291cf60d2806a8e770c9403280fc8e730b0c1a0473782460c6c19f4735868e0d4a399c2c905d60b42237c34708dd1c36191870c8e630c6c1df472f81220352396c379077d1cae1a883fd87fe10e2120c3fd050508de11b800b04811ca60e482b50e4f113c1e283908e4b10342294723862a0b62390c40708560d441d182ce8e3f0c5c03280d101f51c76227871b88760d9a38cc31704d20c2a38bc3190e250ff621a83fc8e2b107c198471381a20c32388c40905a11c3e0ee82208e1b028416c470b83b60882384c18306e11c0638083ae8e0f0d9c379c3af08ba10e2140c2b1050111de08780ec88eb0d241b3447386fa0efa238c2cb06110f2608883c900c111b618f80fc88cb00a4034445f87060a6206cc30b01b1115e19183be88ab06f40f04295863a0a52228c1e307d911261bd83748827020416043e986420efa1f2c0290dd10f661bf863c879b0dfc1df408f811e02b211cc03704710f261e783e081530f240fa403d83ce02a41ec803c87270e4c1df41a7803a08ea09cc2a7029504a60f3812907b202a2093c413074d00b601686e880a7069c1df4027804e049c029813907ca0fa21b5c40308a50da600583cc80c7013c0314049807201221b3c3b106d50d561d8836882fb0ec41b3414b87560d52029c05302f901860278060807b00f40a5442d856209fa16ac3ad05a90b4e1d682d285a30eb416841f5876a07d2184c3b306110c1e1d9830683f30ed40fc41f7876a07da167c3ad059d0d5e1d5835686a30eac1a8435387560d4a213c45f08a1104622f841087ff117c21643f988da0ffa1f2c45707c90f4623283d087ef0fe41fb43f587f20fd2212c42708491076213841c8827109c209440d884e1032201c42708050fee21383fa87bb109c1ee443b889210ea219c449086510be224842e886b11dc21a43bb88ea0eea229c4730775113e23883ba874f11541d343e788a60e9a1eac20b031d04a601e81288153023401d80a887a70ecc383427980b21bca139c05b04e501be02a806e80d70154035427580b609d2124c05b04f105460218150829b010c0a6414f8086053a0c7c059031d062602c8188831701640c540ad808202b2034c05500d1019e02a806680db015403640d780ae035a06ac05701a9091e0228246848b01141244225844a0912097c043025d0f3600e814284ef006c003823c836f024400f404b805a012a031c3cd00c504a60db81288157016c13b407380e60f54055427b80b609ea1e8c3d100e50f06236844f074d045603983e702290006000807307a60f021e6c3cd00e51c1e1668329060d0fbe23683ee878f0f1c206441788da105a22ec45f08b9101e23684068c2b047407e43ed83ee0f261e483ec8797115c1e5446788ee0fb21e7c467079d11361d383bb0c2a1132237c353031b0e9c0c68428888f0a9c1a9443f88de0eea21bc12104410f361e8846507990f5e02d821b8546020a0e6c08b043607321eac3d708ae0f521f5c11d044102a608080a887a7119c1e943e7888e0f7a06cc05701b10f661ec843f07cd063623b844c828b01640a2414988da10da0a2c1c1031904fe09f80090289036e02b80da825304a40a440db8126036a0e6c1cd00e60fac223c46507a10f161e284468e0b015c06d46e782460882235c2fd056a1bc21e3c3c708c50f0e1e1846b0dcd1c0e1d783a90e031be422d43c9879211a623483ba8df71bec19846ff84860b8a37ec3330df7107c37cc3c308d60eea228c451074d102622f84088def101420ac4770829103e23b840e8deb075404146f383820622378c3af06621bbe22e845f08411bb61d682ed05920b3a375c3ab06ae0a9e1dd842d08be11ba122c045054e09120b2c383077d012e01f816500950ce619c83be8dd300fc02546e787520eea31ec325077d0c161d9825d060a185e1dd84150c2b11dc234461388b610ae236842a8be30e0c2f7c31d077d17b61d9825d061106fe0e48390825f04bc0df81508a3f0ecc19482cd0609096617882ad04b1147628e82f305ea185228ec61305fa185a28dc2f305ea17c228cc51d03d607bc28d82f30a31147628e81ed0bda0bcc2f7451d8a3a0bcc28f43af87520eba157c2af056a18f212cc24304b1) (ReplayFast.packedGroup 6 0x188c3b585e88a430c5c3898078851b145c0f4856a80f301e438a83bf051a06b40d781d90a42084c391c0d703f91c761d88349088d1c5618b83be89230ec41a484908e0f116c20b851e8ddf0a8c19e4689840613aa279c3290df9124e19986ef075d06de02d82d705b2088c0db448d8ade07fc2c0444187520eac2f040798c7a01e221ec12109250fd620b871487cf10d422043b98b8a0ede2c2839d83d6156a169c7750b1907e6383858a83e7174c073c58903d6157a071c7570b2101e603c80e303f20e7435283b9076e05d412d872b0e460b2c1a48367087a10ec20e847101ce139c0f983e681cf096c1ce81750d4a1c8c1a48367087a1074238843908120b2c10180e705a608bc2b7439d8aea080c279439b881a10c20fcc0e300f207e2184c3f507360e741b3848d06110fd623483f5082a1a220fcc17504b61cac1d686ff08d2105438e83a503f215e42e780c909ed1c762be85d109f60324238456583d61592383c1eb0ac113f60f5856881c7038c03c84fc8c4713fc103859489fb17bc311820b02ea096c3b9871d0e361a9c383876d09fa13fc27c86f38de60aca311c20b04b605d43b985e90e3a1da438d85d105f20ecc38044dd868e1d3a13dc14908860e320d0c34f07e905fe15a85a481c701e412d81a102fe0aec1df831d0732076407141bb85e60bf431140e382ea1dcc0dd876104f613a42c684dd01c60e9237bc2cb0dee11c23bdc1ed0ac11bde37b82ce87fb0d241fe83508e431c8422d427b8eda1dea0bfc07904f600440bf805b0efb084c04141bb8ee61df43c0877f0b1216540dd85868f0313d43b6858a8eff1db427984ff037613c23bec5d10bae17a40dd85ca8ef713fc0f784de8edb081c1d285cf0baa17842e4810f03751c6e3b7876c89bb16142c4858d08e20d2438d841a8343076c1df8287073101e60d08317061a01e439f418f89ba030208cc50503da154a03cc77b00ca0c5c131805b00f207040418109023203e203cc00f00f2063a1fec3fd06cd1dee18b87128eef08bc37641a183421dda3bcc46b0b491dde18b830c8e0f16342ca83490e0d1dd60f585628343098c02d81a08ee70ea41d685c48e3b175427a85d70b160eac1a4820707eb0ec438e41f98776113c1fa843b03f10a7e14f84388d931b242b6820309d11dc62c6820709ed1dbe27782070b091db62df85c30ed70eac1d2476989f6081c2c84767821e03aa3b2c4ff0ec707ac27247618b221d7e2f4875783d6159a3a4c5930ad207ac2f541a183820684084800d01051cae2df84ef0ae6170c37f83ab0692080c38e43a587620d2438e41f986ce0e941a481f90af11c8e2bc820309ed1bfe1da83b10af9125e24b84bb03d6123a364c20703fe139a353c2f705f216a2352c57d040613ea34fc55703d616a2249c31f09251116116844484af0aa412b468f862a1c4a14dc32505351a261d183088cff0344187467d877a1c4a33dc2ff0679120609084808a430064003814089bb023c06144cd8466052a133c2090a81039626680e50d4d095e1298256825708cc117852082030dec133836e811b0c7c265405182560542000c051011a040400044d9864a03f226ac2cb059d134619b83be879302141e444cf894a090c25844cd81d2037c33f42578dae095c37044cb87020efa14dc38300ca0a6a263c07b002213161bf837904e9130e1a3835089830b2416744ad808a010c020869f03ce1b0a254c31901a203da23dc47b0e29049e09386fe89470c6407e406780ce18f4035449381f211b404887048923113c21d817c87e70fcc20e8306891b10ec20d41f7818a07da245c45b08560d42244c22f090f0d241a84481863e0d0223fc22d06a111ee17b8479845e1c82226c0f901ee00bc0354445868e0d4413f8375880610c21b5c3490e5605f21afc36b08590ace1c3834f02f9053617f8722802700143a8835f000a1d441598077002a0534002801300b6016425e844509020dd42438489070e1a940f386c8888b07b424843ed87fe1112159c4dd098a07b4245429f87fe0d4a11fc40f05c900162498005097908f61a383ab089905de02d805706320c3a063c2b10df5001600284908153048c05e4005891a128c00284790eae0ea42548201076a01360648450802f07743734005891a11ec24684a3015211e410083a9076a00141dd83f500e6032426b84d0800b123410083b5000a0ea437c845b075e0bec2664005891a128c054847904020ea41da823d0e920de437c845b000a0ebc17d84c6800b0ea410083b507760fd400b8005047a08fc03980c909ae0132039c1e303ed013602f820107520ed437c845b08a6100c02d805900260154026805709b2135411983af0d1219ec142868f0cfa0bbc0bb808d053e0acc0638072847b016c02a8017000a0dec11e40a983c612341d480a907d911ee0f183a901510fb6246847b094612b418983bd03c608041d483b50e9211fc1f644bf84660d42251c7110986128a1d3c3a708fb1034167447b891a015402b84bf08fa130424684bf04020ea41da86f908b60ebc17e847a88fb11f419784a288fb1d7c23e44a380aa015c08e80f901ea0c6404b84a28987015402b84c18646047407c44bf891a08041d483b50ec2132c25f84690eae105426180c907a61302265c761091a08041d483b50df2116c26583af05e6133a265c48d0752)) (q (ReplayFast.packedGroup 6 0x62c1c882e507160adc00043a58772165417c85910b0e0ec4164870307fa0e94007c0d1001d184e1d786130e951336207845885ef08cc117861e853f0ec414f407585ee01d21fdc3fb086111ee19482e285d70bac3b6429f84ba13320cac349071e06540ce829f03150c3e1d5878883170d241aa4075856a11ea00ac44f069201d2007c325061e00540c581fd001e07043be430f84c60c3a33fc3230cfd1bde102853289ab097411984d50dee102c062843b0f1e07f22f1c2330bc51c3e1cd835687fb08cc1fe470787621c52376c07f058119f6162808103c119ee22583308cb71d1c1c84659840a1c0a30bc6170a0d112e212844a81f700cc07d464f83920e3a322c2050b2918b604b80f68c4b08ac37644fd89fa164a30cc11d0e1d141e16583068a071654102854083df07bc0f5850683df140c0f785548bc70b2429541bb8c321a9c0dd85e28c33189431686188c4b191432782f50c4918b617782fb0c59005602b80150315186631782ed0cb1178e32482f10c51158e15882b50b2d146628c82fd05e2173228cc5a908eb0bcc2cd43f587a60ca41fa43a58a6a08142c1439d869e0e1c1aa428d87660ec42e841f983f21762141c28d0b29092602b805501f5088e1d983b10cb503ce1d983b10c31035e19483f50a3d02ae050861480f30ecc2b1401184161d8403c801101560c6c33e867a815702ac12d82830b7217642f285e10ed216a2055c01100f20a0c055820b073a0924111801b003a02ac169858d00fe0ea412d80d703160e040fe876b02ea07641d284750872117428c80f28acb15942c7418b83fa07040c5458d8646028416d447d85fa0d4c23bc613075d0e7618d858c850701e40dbc37f07d10046105801081db0bfc39b40eb80be11da008c0790d1e0e7418a830d036e03141d8825b088215042c58011050613fc2f0859508820ec42ec843f08a61cac08783ff07ba03ac076809703360b6c113814a802313fc2ca80c5002216e42ec805f08a60f7423b41b780f21a3c0db876309d106de1ce80790d1e0c5418683cd036d0a0e15f867a836f162c1d480c50762096c008843f08a611741ee840308fa06dc3b3809705b20ba41d741b78b060a0c29840118b1a09d400e801100160bfc0db458d854619ea23ec53b0b5e0a0e02f828301de089c04b82da873b0e0403c8327862a0efa03cc20b00f10506179832680f301e42e28585073a01e603c820b0ec101e61058079034205021fec3fd090d11c6117848907fb11f421841a1863a0f320a0c3fd00f219f405582490102007400d81a103160ec412d87950bc60ef419e81fd05d20314238858d0b1205042c14471875a081422986f9083a116c23883af0ba5178e03f87230b5b0c7c1df41a187fa02ac1248079003601fc12d8381077e0c7c06b81fd02ea06822c5c78709c208142744079841601e2079c3af0c4501e6079807906fe18f42c584e109d213d435382050bc501e61bf8079077d0c9e194851f0832104421381e505c903ce1fe820b01e5050611986f681e70924005801d015602041d883ad04b61e04079818b0f2a0814229841d03fa031423885ad0f2e173a079c25b07020efc3b5832703b2050438383490f3210e423a8175035e03cc0fe479987fe0d4411987858ee216e2383c5d50bc2173c2e482f90e0e0eba3b2c2330a550b3e17b822f059d01e619280788cfb0a8c33e4563859614aa289c51303da158a38ac20508a519f615f80aa87fb0ff43b24401845a16621fec3fd06fe0e0412d867d0e2a100427d471587fa1e1438a47978762133238ac20b06fe0e0412d879507621e5c2dc85e10e2a16523cbc3b10f2e1dc426682050cfa13a23cbc67d09ed1e5603785408f1f05d423a478587fa096c1d8837f07021e14104878f099a16e410587708f1f082c3c785e08f0b0e042a08381041601ba38ac20509990ff638a83fc8e03051c35845e387620eb437c843f08b60ffc1d785e30bc1162e1d88787075a1e142ca87010b151e161d88787075a1be422d87950f0a17823cac1eb0ac20be41d7452b875a14aa3c9c1dd07311e4615f83408deb1bd41104785875a081c21f83ff0bc712242d443fd84160ee41fe85e3075a1e1410584ed09c213ec27b84e9046608143c4478586320efa2f1c3fd0416096c3c284018b6a14fc2ee85e30466017c1a382830f0610023c2c78f0f0e16e43c285e08f1f01bc10487710f0a0b4a3c6c1eb0b1901be29681eb0a6100c6018806e899b08cc1d68453087e0e9420183ff0506066c266465785de0be432b478b83d614b23c4c34907621d3a3c3c209040e14c23c2c23306920ec41d6874e8f070ffc1a84775806201a21fec3fd0ecb082c1dc43fd84161d8438b852104160ff427487170a420ff43b2452186260efa1fec3fd041614843ba87818b2a162c2c685830eff0be4390c2330e420eba3bac25b040e0ec41d6877f0eea1c0617c87008eeb0ec41d685d50eea16ba3bfc3b1075a17842dc877588a6113c1198403085e0a0c0a5813100ba06ba283c1ed0a0d1dc62c181eb0ab11dae151839881a7034c18643fd84160ff23b4c2ad08891c6e151827487fb05d4290871704b6068638d872b03421da43b8847508720ff41ff8207090e08cc2c141a1875a06843b580e2834317740d085da8d070b24341476d846613021fec4ed09ee08cc1fe472b8bc2) (q (ReplayFast.packedGroup 6 0x1a9230fc04d0c3e0474385462b809a175c17e85e88c4f01340b2861e898318dc260448b8e060ebc1cf848a894f01340bf85d6857f18dc3bb42a78142030a14bc2ff0e19091618f84a6809b17a42e5804d05d20bfc2d285c3075e189c22d404d809a0cfc3af81230b21013618d831f0626170c14685d1075a17a407184fb0ace082c2be86a50099046e1d58347054e11fa033c62b057e0dfc08d8399037a085415f831d06fe132c0088245052e00cc033463787360d42316c2ff067d18ae18e87908c4f101c3bb85dc8c3f14fc10082090afa003c27d461d85860cf230dc30b077a0dba30bc0df0df9181e1bd863c87830ed40f183c085ef0bdc313822d0c6d14a616483c683f70bc419486fa825704ac0fd85288a4b16842cb82330b3107ee0fd812b04561492095c12b03f50fc6151827286ab10fc1cf835083eb0d541f881f48bfb0e041934069805e01a22fdc37d030606ba2f1c2b107190d161c181b0832f0c6c1a24193832e1a3434281930d15171e1c0838305850b161a382c48973089c23b434185de1db20a5c13102950a3e0eb8220833f0a3c05d419b87660eb430b4197832e1b2c0cd86b4832f067c0cb86b2811312e41a040238112008a056c10b015916ee01f80828b270804102856c80a3053c0288172813b0c6404e415f8d62057c337458982360cfa129c253049619ca2c2c1ff03c61c92168c2b10669039616482ef05a1038607280e089230eac24845838416075c002447788ee121a2adc3830c79153e050873a8a1b060c267c069035d131e10486f889730ef41ca44b5833a1712258c26506dd12be3a88004895b156c0f6850c89570a2c15182c2894f048419f44a587ca030a0c5c1c50315069e00481a6893f0ca4378449d805201aa22cc48905f611da184c03505ad0246048830c852b0c8c16d4245857e0a520aec2a50489055e0ab815502b61af20abc6b502ae1ac209ac3b10611038633c869301c21a52024c1350bc1008e011815d009110ce03f82c286b70e040d5433386260c32170c6ef06150b7e1948332806f00dc0a142c5871a0fb41a8427b845e0bec23b835684371dac1b741f784e20c2a0c5c349085e10ec0c5835282fb09ec0be401587560052081c10300ae086a0f3c10301a901ee0f181f6808b03241e94043895612ec03d80450082129417984b100860ca425381e705920b8416f84a1062a0c2c1df825b098e12e437984b504d2127c16282b10d39079e25284ab091e12c425d82f3093a0ebc121846108b210cc20782e703ce0d6c1a384ae8087011402184ad0d86133c24e44ad891e12c402084ad06b2079c35144ad895a123a2a5c24f0db10f1e1e383ae8317062c0988175035515261c0854783b60e5a29cc069036114661be87088a0f0de41b843b780ca0eda067c319019d13f61d586f8839f073c04144d586260d0210ec20503920872236c3b504061be222fc263061510d6107820d010502f618080bc883b02e407e4417824211b2124c3230142092204ac323012a007a1fec1ff0a5d033e067830c87b3042438240cd819a17f417d8606819b0be420b40cb83b606c2057c3fd0a810276065830c812b0f6404e80cd012a02bc07b441785fa17ea1fec57f02f217a21ecc323003e027416c43b7864a117a1d2c31906150a0e0f7828284bf0df42d64199833204cc174800f063e0c141df831f0142047c12f82dc860b0c141b3c2fb060f0bbc2cd43058b320bd42dd42b785f60bbc315426185120efa0a0c22f0f1104ce0a0800f04c204ca14fc34908fd098618f80a1023e0984147c09301ed088e0ba822284c3028405e425f851e0d12111c25b06cd050600782ff0267082c111813304be038c0a080e709aa0f643b8425f876e04ca111c13309fa0504099825f04c21d5c14f85390596088a14fc3b10cb109862e1853703920ebc23083c5071e0e1c2e0425f828216142c88589059611c42c0419d84660672111c4710a65067611786208267082c0cc8133033a15242a784d50a8d06760998199033a0ecc11186530c3a19041028764844704cc0cc85c509aa16e2099c199028204cc111864b0caa178c31d419983320ecc1ec85e90a82179407985ea833b0b2c1668648833305042e940f3870e03ca0cac2b901050506007831f0e25003e105800e826f0bcc323400f826e003c1694137801e1782037c5c705ea167a007c20b03f2082c28c813701c6003c09b806f0766050432c855482830d241d983ab03d6161c19482cd028209743b883d90b2611ac2c0400f8416003c09b868f01cd04de105813707660eac2f485410b2a17343228329059a0c142dc83d90bd61ca42d44137801e1a3c2e941338c3608142a5400f841604cc00782d28267003c2f040f3875603cc37c84690e3a110c21a838f0326062a079c195088610ac0a4874b0332062a007c20b03f20ee4079800f05f21d5c1d886590f15003e07983b9001e088c1d585410b9a174c35385e9040a1c1c194829f081a107437e85070b721ccc08680c5064a18b2007c0f3077215042e686a70bd2081416483b10a5608cc00785b881e70e941dc8595026603cc1d585910aaa161c2c483490592050412e83d90b0504ce07982f9075614c424a85910b2615542c3858906920b2419481410c260ebc381825f04c2066409b8133033a116c2308459082e05241e2840f060e) (ReplayFast.packedGroup 6 0x4cc11180e5053e1e12187c227061d0f4615685b6868b0f441a244e7840e1392102c2050a5913861c3818a826704cc3c6419f833e162a24fc2ff04890a9e17f82a685c70bcc17143fd85e6127a026c3b100990d561d5835483f70ecc0fd4015876200521f7c37d0a190ede17a8476869715942f2413382660ff2111c3ef04460eda114c22906960d4226ec3810e61134e117822d0bfd12de17a84b88427084c10884b6894307b42b4419f801e0ff20c7c11d033d042e00d82748183063c08580c087cf1284270820109cd030e09180c28013002409d853882e30e041f3821880a301440b841378cae04da266c553040214b2264c579040214f21fec59307fa14c2250c209040614ba0d5c3e70355120e1c183e881fb127407e445180fa077a1f3c77503590aee15d808280d7001c0354307876a0c1a0c4c01d0311065e17f8123032d08d628282010a0100ce01980fc826f04dc326400386420b6416b823500050c2618482d8854f047c1534111876a0442135c30b051a1204135826f0e350c1e1d88610860712842c041b7841213f2088c20109f9036e0eb86e681470eac3a740418b52039410580410992036c05181110905028e1f380a30bfa167206dc3e701ca155c2758619099901062b783a90082134c18380db019211442ab40db89d6028c1f380e5036e0c8c26983030142047407e80f7093a036c05d44d387ce03942b780a3008205fc34484d28993028c07680e4822f05fc19181168907132424144db83a6020a1f3c5a90146039402083e709a71c0c07684c887cf03941f38689041615ba266c1ed0a1112fe0828214891b0bfc09243e787ce028c246829381420c8c1df8323052a0a4c30a448d87ce028c246849381420c8c08e80fd0a460a52246c0a301420f9c0518323077e047407e81a504410f9e2c080a3097e0f9c37b84cc87cf169c051848d052e02841f3871f097e16a439d810d0b3e166c2ce832909250f9e051848d0d1e0f9c25fc2e90e190f9e2d480a3052e167c2cd8563093e16721e8c3d105350e760bc8387073a0f9c327448d891a12fc02085a909921c0a266c0410e0616a2264c4750b3d12fe14b80a28223082429940a38222082c07240038006028a1ebc00307ad073e00181ce886b000c21a41038006040a04ac0030129065600181948977000c37a44b780061d0a041c0030105007e001801e894f043c10384f28943081c275430d861a1cfc28344978a0e1cfc199448f8246135215cc003057210d2242c31305c21872241c0410e050c1e1008532822316642d4811100820c1c38141118ade080c10081110a66156c27543ef870601940d7418b878a062c1c743c786f20dba1cbc1ff094d04462d485990b4614942d081110b350b5618a872c83ef0c5c0b2419d8c52067431841dd800607dc00f40418082039634f8580814f09bc30d404386f20e5a020c20b076a15ba01fc65b075d000e02184bb096e0ba41d78003092e00fc2668097097e048c2508461078a116c20380e505aa1d64264822f092e07740e284db09a60fbc1c8403f891e12ec2668097096e0ba425f84850a52120a006c3a1078d000e00184bf0085000e01f8497001a000c1f580a6807f00fc02084cd060202fa266c497008200fc09180ba891f12ec0f6848e822f1cb4007411386fa0dc2038c11700e2044a15fc22f068e0afa25fc2ff096f125c020803f02460302259c31505b50d16032834483fb0eb434140fb830e07f201ac03501f5129e1d584dc871314f410484f684a7094c33b854b0dc1095e12d851e84a7095c129867485570e24155838c85bb0c8c16e424b8db61b8c12586e488ff13a43b1862287f7080c27f4169825e05a20c0c37d03020dc21f9c0810e710ef618683bd06e103d607a80fd06320f621f7c2a909a906361ef834703190f7e1a3847e824f0bc41668329024d0e9e11780ea86b70ecc1da857486570ac41c8400b8036002c05342ef87e601ca0aac2ef09e900f60aa803c85df080c2bb42e3859a0ca41d784cd05c5028e04d80a3003d022e303808a85c30c4c170421b86f2086a146c31308bd08660ed835a81970e040654107862a0c2a06dc10701b503ae1d683a680770814075400180760002079c3b101e5053e0e1814e82230d1c17784c080f717a403d80e2809b17a402685d70222170c17c83a1051a1bfc1e383af012e118c21285dd00f6164402685d7021a043c25484fa8223172c2f4804d0bae01ec2c882f3075e118423183c5084a0f7c27d81110b6a0ac4195833507221bfc10c8702822301342eb85e905e60ebc231842507be13ec2f483af08c6109423083c5009a175c03d8591094e04421efc04d0bae17a4179807b0b22043c2ee43d1838a0aa41c8432b8bd201342eb82f30562127c34785d084b30fec12c41b5868e0bac1cd84be82ff0e0422b4111866a06fc086854f0a7d022e2ad800e80f717a403d85cb009a175c2d285e70ba20ca43bc407b82fe172c02685d705e60ebc22d83ef011616d418b862700f5022e02685d70b4a179c2e582f3075e118c212833106560cb419a8461078a116c1d48217096612dc2f18391036a022c088417f809a175c2d2817f0bcd04461e883df041615f4236811080f7159c186820b00f615f22eec17f066916962ee85a50bd2187c1d7845b09fa082c37f45a58c56169230fc61f0416)))) (q (q (ReplayFast.packedGroup 6 0x3341fe83b702221c842b9403f878601ac382403d843610d2018c2370db61b3c0dc809f09a608bc0bc8634805f00fc017814900ed00be017803f01c61c6401880e7007a0ecc1e6803f807e0364076806e81b30c1401fc20b006300bc01f832102ca0f9c1d7845b00621c6437f8702807f0eac1d7803f08b5034e1bd84b0819712b417c83a2807f0d1423c804080630f9c018403d86f6060c109826506e500c61d5835b0df100be0178771005e00c42d983470b5e004c098847d0b2d00c60178013026203b42d5827b0b2d00be01881eb007a155c10b802f00ed00f610b820708fd00c601e8013026200c40fc81190b1d00c601e80e301b200c43c3837d0e620572018c03d093607bc0718013026200c409e813b0aca0d1c0f083b3076a07cc069856c8063036401e803f002600c4298805f026215941a381e106ba199201fc0e3092e161c2c780e701ca0bd401f403d81b200f410180cb002604c410581550af604661a38168807b032c009813104160104116803d0dd60ed42bb40cb82de080c065820b0231032e06d80ca82df03b400981310a4e0adc3758233080100de0d3803682d311f402040d989d20364009813101da13d427882f3075e116c215873509f10366009813109de08cc1ab843109e210341a0401381b2004c16940d98026038c06c858b0a321b220aec76f05f61c8206cc0130f0a01dc020802f85ea00ba03bc58703d6157201fc3df0852103c1d985870aaa090c16682e703ca0632009c0130a2600fc03b81ed09ca080c105855280ef004c01f84df0406082c282403d85fa00ba009c077002600f41c4401380ee004c06c804105fa175206cc07704161c0c1da857880ef00fc065803d83ae01dc01e40cb84160f9a01fc03f002601ba058c3b503c101de10c8169019500fe1d7845b04460104116838a807b0d740eb817302d6119409781a8805f08b424540298a2612b400b83670e41005e1c8850a802703b40098017007a1b9c0e283ad00f6144c18283af08ee118418183c50659004e076803f007a048c1be807705d214840148013086a09b41a183f106dd00a601783ef0bf600a40614077807a144c1d483af08b6082c1a28721083900fe00b803d007e0ba4373807708a2077c09181bd0b76030201fc03f04120e24390833e807f0ebc22d83a90df20ed4105803f0af100f606d803c807f116c11183450466107201ec0ed060a005c091803f090a00f426a403f84160f9c02083af0e06116c1d983b5070a11e4302403d802e048c105800506ba08dc15483370866057416183f30546036437381c505ba0ddc097816f016200f401f82f70bbd00f636f86c10d6e1b5c354803d0d3502260e985830105005e00b8123041612bc10784bb06c20af40444395875611ba0c6c3ab0319049e1d9812682e3076c0b841d5876a0e5a021c3c700860de40ea8395041e0f5a20ec4ed08da15c21fec53b0a6a1dfc29b43038b6608cc2e0409f845a0102019c09f00650bee3b782fb06050f362c5870281570c8c055406b80d610f21e1c121063e1132126c0b704990ede29a82010ae10eb62508514868b13bc2368572856f0d141d982b70b790e8e3bd8510872307b42ac438b875213b4236820b0ae10d1617481230399082629b820909dd0cfe27682090a6901be03782fd08e90a4618b83cc83a30e1c12e817c83830de41cc41ab870207440e081ab035a0a441cc419d867e067209cc3ab0271042e08581e684db09b41b7402f87de00bc2fd41dd87660ed41c286050c021dfc30640d38626034c0ee428986f617ba12ac2270689094626882890615093624e841c8497092c12686d904a21b5a126c255049a1b8219fc33f071619420b4c46502d10e3e1bd836e871708ac117863e867f08b41178638855f0abc19f40d38626034a028c35d00a107861d5844680fb01f40f0438587660ed4307435585621c9a0dcc22d045e151201ec1b906b200f20efc08103bd0cfe3198621056218ba03bc07703bd04560428114865b0e1c1c742dd89a206541c2429f84a601020dbc2b5036d08161568642836f19ec1c8414187560502025c0b30095062e117870f0eed04ce1d6844f085e08bc1a883a30a55038e07182d3026606dc1dc413385a604cc0c58205053e0ec41d486f908b615741d782f501c9081617f80a10aba0b7425b80e48317062c1dc81b705a5062e0fc818b07621c0c102832102ca067a14fc4e70aa908161d8813307520cb410284e7053d081610281f90ee20b4c3bf83b8840b0cb409983b1075208140bf833f087e11742ae851b075d0cfe0ff855d0ac215642b485530d1e0ac41fe855e840b0ec41d48205053f113c217877105a60a7c072432d82661552155c2b1037d088e22d845d08560d520e6c313067d04ce09980e2836f1164072418b85fa0392099c1eb0265052617a8040826704cc3c683b908b21602099c78d0b0e04cc18d82ff01ca0edc11382d6826704cc28e81ed03f2039427485870f1a0ea41d7845b036e14c4231842508c20f14215849509320a7c0a487850e920e0c15a846b0556062c1c88335065a0e2c0e641b78762131a0a4c3af08b610ac1d8829f091206dc3c283b90a620c8426541338266161c2c0878d05ea11641dc80a105fe12e416e41338a3a04cc1d7845b07620f0a099c3af08b60524215878d0692184c2438131044e) (q (ReplayFast.packedGroup 6 0xea427b846d0af1004e023801300de05dc21a4013808e1c64009820b041e013c1de81130031013e023861b044a09c438c80130416013c005836d064e08e4020830106ba0b1c125404f8016141c053812d01f1011e02381f7001a002c00d804f0b7e0be41d781010b91013e03d8047001a17f4083816704b6028c37985da808f082c006803989920034105830701461c0a00cc01901a900060a9814f02a600040358362805b02b405d402b8082158c1e8400181ea00040a381ed0bc90006000804702b200ac10f86ad02be058403580f503da07a40a9820b018612f42bf813f041604b435d8051041e087c35680870cce19a401c81910346073c0898687053a01ec010817b009d00ae07a81ed03d21652000c1530506054c33783e50d0e03d400081ed005a1ba4039802b0d5a128c34b80e909fd013e1e48063009e080c1aa406b82a60d840a9814f00d501ce10f815680d703d40f681e902a616542a4813f00921c042f2400181be054c07a80a9059a01ac03a8153000202a407a80bd03da02442e282ed01be01ac27f8093012e1d64202846700e5024607680df01ea01ac0a980a9059a01d600d832901be07b427f820b01c215fa035c0f502a600040f6811d048a01d403585c480eb02f40a980a900360bc406f8329017e178403a809100a101ce06e820b0afe032c0528072817f0d8c2f0870b0092062a000c00102a60d8205ec55703da16a2000c2e902a6020400085490b5201242f080bd0123054c04085d90bc215ac2a4804901be0ecc05482cd065202fc04840bd85fe03c42e2400181be01040a9808105d201442f080ff0bb20ad42e682cd06520fd406b8331036e02f420f842102b6071c0e582a108561044114835306ae0b941a68231000103fe0a980810bc20bfc2e285cd057e024207ac153010215aa078c18b0151038606580a505dd037e2af81ed0ba5015e117839f00ad033e15a8040818703fc36340bf8a8217843a683950852079411f40b58102145a054c55d02aa143a04ec09d08060a0202fc5b909fe017c2a04017801a1594006801701521dc40a280e7008102a6006801701c6051402082430e320b8c0f940a5814a15fa049c1230152030c04983e501c1028e0a4813b0b910276100875a81231794006834a8113022416f408182ba07ba033c31708bd01460b385ea809f013c08a401b83f2176400685d4802f00340fc401189221d4c13e80a28017002c008801b0952033c07a818f0666042410a83130616135400b828b09560efc040816300cd006e008818f06660424028821501aa006c040c3130616135400b81cd04a20efc26283f280a30044199810906260c2c26a821107ad005e18982a30615002e189818f00160c3400b8011039a02dc199873f0212044c397828304221154028400b802213540e6831304a2005c00884d5039a0c4c185871b05fe002a00bc011039a135405b83130e2e0c2c04e82a304a20efc00b827500cf063c1898215037a070c16185c707260da40b6401789aa0a8c0c78313061a0b0a008c011002e03c4199401786260044048811106260c2c1998017067a08440814017816a004600b8105031e125c189830b0666004410a80810022019c08f810a802f041400b808104220ccc0498313061608940a6811f03ce02fc05c833d02320b0a05fc0df067602fa06fc04106ba09dc129401786260c2c112818f053212fc041801707ae1c5c170848d017201041ae80de831f0c4c185818f0546123a0c7c299086906363bb839b07bd061e156828506ea0f7a0bcc22b008105be18d862c82db05b41414169840205e40f1834f070e07d20b3c5df001a1d220b1c465011a12720aec00d0a2505560f685cc828b01dc2e640498a2e01242a0414384ce13fa09dc00d01c504e61a485ed0f061062094c349076204e208cc28704c104460f383328033006400381428203010422d84070b7e18942d840c787660ca406340fd8766129a07cc2c10381029606485d2806b0c8c05280350529039e116825907bd03962ca81ff0afd037e11b8252819b0b24176847081970fec2bf40c18a8208042bf40bd856a0cc4225838c81330d1c260405786a20e8402b8430811f0abc32e82050c65022606f83d280d7028425280aa80cb0c6c08f80a101fa0a9a02ac05900aa06b202bc40d059d00c6020809f045e16aa00bc31d09ae0a34041400d805e003400b8029886e075c07680310051005e02b802f023a003411080d9002e02ac0d2845680af00340178031823a0c9403280f900ae082c1078221017a117c0e7400d805e00c418f800d048a093421b8711092600a40c783c30132042426d831f041609ac1ec4031805e003424981bb005e0474110820f001a005c044820b006201ac037c26f074901ae0ee83af00d6116a00bc3a3095a1dfc00b4031805e047410581450442003402083010062059c060400d801a0a4c017400d80de00bc08e800d0416001404740bd864a136407c809907b1023e11081bd041e0e3c1328082801b00bc192800d017a03da006c02f0132025c0dd800f028a083c110808f001a0c040a980c102ce058c35086c50d9e032c09487050d55032e110820f019a0222006c4ad01960034381823503da133206cc1d707d502f604980bc819b098c1d2401f82021d040c3801e80df00bc38882b9090101ae1fe811109fa) (ReplayFast.packedGroup 6 0x90c020404d85e20102006c3110019011e134800c808b09c4006403181a20032013c3190019007e18a800c8023010c00f400b801607dc00585f1002206ec006801100720b2c28c807b002611c402040118906002e00280510102002c00d82b10a3201ec0098349088201340578387058a07440be80110062003412d867f004d002e00980810a3201ec00280510016003412e80af070e027c1b540378e32003200ac0150036010402880730e32003415a8201088207ec043401580a201ec00a802d870e02ba00ac191015201ec0398201002a004a013c20b01210076002807d00a6017c03a810f00da049433e8680803302bc00d803106560fb4261400984b60acc057400780ee043c0304005800a001c00c8117007d001e00482910102004c02080190036002414880af000e017c022400988820064006801d0012010200ec20b0009001e00380048013006c043805300ea0bc407e4005800a01ec004801905aa00da004c009000a01ec1bc8027005a141c1b7804704f200741f88273073201fc3a240478f2608340c483f0805b001403d837900320fa401b4009800a01ec0138019001207640e0805d00321bb42098214800b011c220801300e601c40f18019003600b400280af069e021c020812701ce00340408067086900b6220802d008f010400980af07020ec40278019077e011c02b81e300d208f202bc5770112039c0a080590642015a034c3810012051400980cd059a003419383b8808f016c04680e7019a0214190806e805b01c403980550b0a01d2013c04f005a009c023404f815a0024053402d802602bc1a380b100e500660d08081007e010439883810032024c005800d0766004c08d80ae80331cc41bc8041015e002c006807b04ba004c22282a9032d001e00c80090702013c041851900f605fc2418785016606bc267846500d2001c01640b3801205fc04880130262027c0944083810600da027c04f03b2009a027c04f010601762418036809f013c0418381064e00da027c18300f6004c1a4804102ea00241c0800d0f0a1d54116804f087201741ff80b2809f0d2412e8755045a0902013c0090505006600c804f03b2009a041c4dd007d013e00c810500121d1200cc10500120064092817f006d00661c08339073100260ed86e70a920d840ed8381073202bc14781050c3200243a88381077e06ac04182bb054a05c40278237025e06ec18086d50d7e0d6436e400980120e041b08546801305fc0ed8381051e0efc24181ab02e2002400c83d48167052c0d8401380261782017c013005d017e009805e815f004c2f240ad80260392054c013015d029e00980c0814b004c0a140a38026032a04cc01307f5024e00985028123004c311408f802612f2046c0130bed0226009860a810f004c2e64085802617ca040c0130b7101de00984e280eb004c2ca4073802615fa038c0130ad501be00985f480d7004c2a8406380261532030c0130a85016e00985f880b3004c30140578026182202ac0130a81014e00984fe8097004c0cc85e0808b08b40c3402589660032011c25b00430c2c0064001893e03642ad8021000204aa010c49f0ab608dc06c8121063e0cbc0c880dd042e02341b186af00e20efc1f183e107960f3c01184170d220214030802500421adc025867280470f9402981a50ce61adc01186d0807b002c006402f803613fc2bf80450b9900a60cf86f8802f0c5c0064013807a004c00b8297005d00362e981f3001a173a001c2ff00060c741bd858901a600a4041404f807a0672024c0010169011e040804880230d24008402b8056006a021c05900b61122009c01305a500fe01f803d80260d2c01f8013007a00e402082d30ee2063403b403f8bc200f42dc85cd0bca00e40c685a8807b00f41448036807b00e401e85cd007e178201ec01301c500e62e28013077100de01b8013002e0b4a01bc5e503761dcc00d85cd0b8a00e402885e1036a16e401b854101e601ec303814309fe00f438c85d2807b0ecc194819b0c2e07f201bc5e50b9a178404c8227036a16e42b580370706011c154829b007a102c39984ff0836108c0448042808f17942e681b50b720e0c01e842306620ca4021c1f70ba500f6270851900f500e62f0803d0b8a006c0dd80390afe082c28185a900ae04ca01cc1bb008617941a385c50b9a0b242b5801b0ee60ed40f1842701d6106401c84b48087173401f85c4807b17142e681bb0bc200f401fc07b019a16a201ec5e50bc20d1c2e682c90ad614642bf83b503c60e9c020403986fe173438c836f04ae174a01bc57f03c60ed41648347036a0e5411e83c101d616e409880cb08860952013c20b0505006600c8026805306141b8401980320d72013c0430052009c0eb837d00aa083421a826d030205440b5813d006e036c163823b009d00de112836e804f087c014811d00da048c02183650026009c1b48037058e091c027402782a605cc0b580b3025e0b1c04786cd03261a6436986b90366009a014c0130002145a00cc75d041619c401e4013801a00fc01480190026003c01c40138032181c01f8029001a00640098493041604dc26483850e0500fe00c811d008d00a600c8029041e00640098063041600fa031c0190e2208340ca8480809f010414f80b90495011e11081d70101006600680410b92082c17a83af08b6))) (q (ReplayFast.packedGroup 5 0x5c06c804880330bac009400d810e005c00680ab003202840128323023a115c019873d07d5006600680170002001419180a1023a03dc062832f00890036005809900020cbc1da800500a202040298019003e110400484530056015402f83dd01de0274062825b0019006600280010102014400580990031005e000804b0f0a005c197800b03e202b41da8005058e01d4043804d0032007412d82250042107c168810f00a61634113844106bd008615883f90df210b4336866b044e010401280b70cbd007600b8001001607c4056804b0f0a021c0108019809a11040634017801607c405683b500021dcc0258081004e00e400c802f02f2008c1af4001800a014400e8001002e07e403d801300161e1401e825d03e202b40168490803b005c02b81f9007a002c0f880a700f60204054825d026a0324029811f0039015e00b807b001602bc01d805b02d2018a00bc01b002e002c01d80358026001401a8074802f110400d825f00110006000801a8017002c029800f00e5002e02b800b01ba001402a805100ea017c0e4801700da001422a8660802f037400b4057841601ca015c4530806025c00f82db044e00ac011827e809700143a4400b801601ca022c02b008900d601a8081015e027c0ea403580aa07c400a803b00ea07c401f803500f60154028839d015d00d602a8015011e000a018c039037605e42954027802e01d200cc3250f0a00c400c8027006a00be0bc802e806b0c8c1dc4031863e07e200cc0ad001f0014005820b0126012c02b800f006a004c1d5801900620ecc227807500360f143a482ab0101006610587490416012c02b8013006a01d404081c90031015e045804b8b5a012c01f800b00c9012e005837b0095011e03180cf00d5011602683f4806b002c02a403184920c8c018800d01f600d40228094805f1a9c03c400180020024029802f0ee500ee076803e805f00f418d816500b1008600f8020802f002402a80a5002e0014028802f07760fdc10e810d003900be1d9803c803b05bc01f4017805e014c00e80090076005c02b8054802f0ecc1d8801700f6011c010403b80a6006c0048055010200ec1ed83c5000a0aac028401d8036085c0048055018a01741d983b100f6001402881c900c2020402f82b1003a01b43314061802e011c006405d80120154029800500a2015e00d84c70886033c0df402f800a0142004c00500a2002c03983b5014600bc227843b007e007c239807b00120082017c05700a600bc02c831b007d0166005807301920204239807b0026021c166809f027100be0058073076a028c2348415005d015e1c183e9007d01061278040809f) (q (ReplayFast.packedGroup 3 0x401f832102ca002c000800f012200fc00983ab015e00140218003000e0ba401b83b3028a11a400d804f059a103c23d4007800200fc19082d90612026c0084005802600fc000800b001e0244190807b000a0c3c16b4005801600fc17f82e9000a003c00983ab00f60ec4014841f088607e402880cf066a001c0df807480170014105800b000200fc1908165014e00ec03d83b1015e11040288015070e003200ac00100760052006c0470ea5002e005837b0001002e01f83e90003002c1da8001001a1dcc00b8099087e10240438081003200e200bc00d00020cbc00583b503e2005c0538087010200e41648030802f) (ReplayFast.packedGroup 1 0x70006156c000400380060012003c003000a004c1d58008800b002c01a80728007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13384 : (runProg 5 (evenMask 217) (s13384,get4 s13384 0) p13384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h72 h76 h90 h94 h100 h111 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u31 := (R u95 Z1553 95)
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have good : Claims4 f s13384 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z1509 62),Z3674,Z5534⟩,⟨(R u71 Z332 71),(R (R Z1948 u46 46) u54 54),(R Z4132 u91 91),Z6941⟩,⟨(R u7 Z716 7),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z5057 u26 26) u90 90),(R u7 Z716 7)⟩,⟨Z1056,(R u126 Z2813 126),(R (R (R Z5340 u26 26) u90 90) u100 100),Z1056⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3760,(R (R Z5661 u100 100) u124 124)⟩,⟨(R u76 Z479 76),(R u7 Z1993 7),(R (R Z4274 u26 26) u90 90),(R Z7288 u52 52)⟩,⟨Z800,(R u126 Z2391 126),(R Z5127 u100 100),Z800⟩,⟨Z1103,(R u57 Z2943 57),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),Z1103⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1764 u100 100) u114 114),Z3826,(R Z5748 u124 124)⟩,⟨(R (R u76 Z597 76) u92 92),(R (R Z2078 u72 72) u100 100),(R (R Z4336 u91 91) u107 107),(R Z7610 u52 52)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z2504 u111 111) u128 128),(R (R (R Z5206 u26 26) u90 90) u124 124),(R (R Z914 u90 90) u114 114)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z3319,(R (R (R Z5377 u26 26) u90 90) u115 115),(R u95 (R u71 Z1169 71) 95)⟩⟩,⟨⟨Z268,Z1888,Z3862,Z6057⟩,⟨Z654,Z2202,(R (R Z4921 u26 26) u90 90),(R Z7825 u52 52)⟩,⟨(R u28 Z987 28),(R (R (R (R Z2716 u100 100) u114 114) u115 115) u124 124),(R (R (R Z5320 u26 26) u90 90) u91 91),(R u28 Z987 28)⟩,⟨(R Z1232 u72 72),Z3470,(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R Z1232 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u62 Z1520 62),Z3710,(R Z5549 u124 124)⟩,⟨(R u7 Z340 7),Z1953,Z4176,Z6974⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z2320 u46 46),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1070,Z2828,(R (R Z5344 u26 26) u90 90),Z1070⟩⟩,⟨⟨(R u65 Z62 65),Z1715,Z3775,(R (R Z5670 u100 100) u124 124)⟩,⟨(R Z514 u12 12),Z2030,(R (R Z4284 u26 26) u90 90),(R Z7375 u52 52)⟩,⟨(R u1 Z823 1),Z2402,(R Z5142 u114 114),(R u1 Z823 1)⟩,⟨(R Z1123 u94 94),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5361 u26 26) u90 90) u100 100) u124 124),(R Z1123 u94 94)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1816 u100 100) u107 107) u115 115),Z3830,(R (R Z5759 u107 107) u124 124)⟩,⟨Z609,(R u57 Z2086 57),(R (R Z4478 u100 100) u107 107),(R (R Z7632 u52 52) u119 119)⟩,⟨Z938,(R u57 Z2512 57),(R Z5275 u124 124),Z938⟩,⟨Z1197,Z3341,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1197⟩⟩,⟨⟨(R Z295 u72 72),Z1905,Z3873,(R Z6443 u52 52)⟩,⟨Z663,Z2242,(R (R Z4939 u26 26) u90 90),Z663⟩,⟨(R Z1017 u92 92),(R Z2741 u54 54),(R (R (R Z5324 u26 26) u90 90) u91 91),(R Z1017 u92 92)⟩,⟨(R u28 Z1399 28),Z3521,(R (R (R Z5413 u26 26) u90 90) u124 124),(R u28 Z1399 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 (R u95 Z1594 95) 127),Z3719,(R Z5573 u114 114)⟩,⟨(R u65 Z418 65),Z1965,(R (R (R Z4256 u26 26) u90 90) u91 91),(R Z7014 u52 52)⟩,⟨(R Z779 u12 12),(R (R Z2346 u105 105) u125 125),(R (R Z5081 u26 26) u90 90),(R Z779 u12 12)⟩,⟨Z1076,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5348 u26 26) u90 90),Z1076⟩⟩,⟨⟨(R u65 Z67 65),Z1728,Z3782,(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨(R u76 Z581 76),Z2044,(R (R (R Z4294 u26 26) u90 90) u115 115),(R Z7499 u52 52)⟩,⟨Z864,(R (R Z2475 u46 46) u64 64),(R (R Z5195 u26 26) u90 90),Z864⟩,⟨(R Z1128 u94 94),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5367 u26 26) u90 90) u114 114),(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1823,Z3837,(R (R Z5777 u114 114) u124 124)⟩,⟨Z635,(R Z2159 u46 46),Z4560,(R Z7710 u52 52)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z2581 u52 52) u54 54),(R Z5310 u124 124),(R (R Z969 u91 91) u115 115)⟩,⟨Z1212,Z3382,(R (R Z5393 u26 26) u90 90),Z1212⟩⟩,⟨⟨(R u7 Z304 7),Z1914,Z3877,(R Z6837 u52 52)⟩,⟨Z679,Z2247,(R (R (R Z4943 u26 26) u90 90) u107 107),Z679⟩,⟨(R Z1021 u92 92),(R (R (R Z2767 u113 113) u119 119) u125 125),(R (R Z5329 u26 26) u90 90),(R Z1021 u92 92)⟩,⟨Z1447,Z3594,(R (R Z5447 u91 91) u100 100),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1620,Z3737,Z5628⟩,⟨(R u76 Z467 76),Z1975,(R (R Z4263 u26 26) u90 90),(R Z7165 u52 52)⟩,⟨Z787,(R u126 Z2384 126),(R (R Z5093 u91 91) u107 107),Z787⟩,⟨Z1081,(R (R Z2928 u119 119) u128 128),(R (R (R Z5353 u26 26) u90 90) u100 100),Z1081⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1760 u100 100),Z3805,(R Z5715 u124 124)⟩,⟨(R u76 Z590 76),Z2058,(R (R Z4302 u26 26) u90 90),(R Z7559 u52 52)⟩,⟨(R Z885 u26 26),Z2495,(R (R Z5200 u26 26) u90 90),(R Z885 u26 26)⟩,⟨(R u7 Z1148 7),(R u62 Z3190 62),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1839 u52 52),Z3858,(R (R Z5800 u107 107) u124 124)⟩,⟨Z649,(R (R Z2185 u105 105) u122 122),Z4640,(R Z7810 u52 52)⟩,⟨(R u28 Z978 28),Z2632,(R (R (R Z5316 u26 26) u90 90) u91 91),(R u28 Z978 28)⟩,⟨Z1221,Z3427,(R (R (R Z5401 u26 26) u90 90) u124 124),Z1221⟩⟩,⟨⟨(R u71 Z328 71),Z1922,(R (R Z4060 u26 26) u90 90),Z6897⟩,⟨(R Z702 u94 94),Z2254,(R (R (R Z4947 u26 26) u90 90) u115 115),(R Z702 u94 94)⟩,⟨Z1032,(R u126 Z2800 126),(R (R (R Z5334 u26 26) u90 90) u114 114),Z1032⟩,⟨Z1472,Z3620,(R (R Z5492 u91 91) u124 124),Z1472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z1510 62),Z3677,(R Z5540 u124 124)⟩,⟨(R (R u71 Z333 71) u72 72),(R (R Z1949 u46 46) u54 54),Z4150,Z6942⟩,⟨(R u71 Z733 71),Z2295,(R (R (R Z5073 u26 26) u90 90) u91 91),(R u71 Z733 71)⟩,⟨Z1058,(R u126 Z2818 126),(R (R Z5341 u26 26) u90 90),Z1058⟩⟩,⟨⟨(R u1 Z38 1),(R u65 Z1692 65),Z3761,(R (R Z5663 u100 100) u107 107)⟩,⟨(R u76 Z481 76),(R u71 Z2007 71),(R (R Z4276 u26 26) u90 90),(R (R Z7291 u111 111) u119 119)⟩,⟨(R u76 Z803 76),(R u126 Z2393 126),(R Z5128 u100 100),(R u76 Z803 76)⟩,⟨Z1114,(R u57 Z2945 57),(R (R (R (R Z5358 u26 26) u90 90) u100 100) u115 115),Z1114⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1773,Z3827,(R Z5750 u124 124)⟩,⟨(R (R u76 Z598 76) u92 92),(R (R Z2079 u72 72) u100 100),(R Z4340 u91 91),(R Z7615 u111 111)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z2505 u111 111) u128 128),(R Z5245 u124 124),(R (R Z915 u90 90) u114 114)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z3331,(R (R Z5378 u26 26) u90 90),(R u95 (R u71 Z1172 71) 95)⟩⟩,⟨⟨Z270,Z1899,Z3863,Z6059⟩,⟨Z655,(R Z2210 u59 59),(R Z4935 u124 124),(R Z7828 u52 52)⟩,⟨Z1002,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),Z1002⟩,⟨(R u57 Z1248 57),Z3471,(R (R (R Z5408 u26 26) u90 90) u115 115),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u127 (R u95 Z1583 95) 127),Z3712,(R (R Z5557 u107 107) u124 124)⟩,⟨(R u7 Z342 7),Z1954,Z4180,(R Z6980 u52 52)⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R Z5077 u26 26) u90 90),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1072,Z2829,(R (R Z5345 u26 26) u90 90),Z1072⟩⟩,⟨⟨(R u65 Z63 65),Z1723,Z3776,(R (R Z5672 u100 100) u107 107)⟩,⟨(R Z515 u12 12),Z2036,(R (R Z4286 u26 26) u90 90),(R Z7393 u52 52)⟩,⟨(R u65 Z840 65),Z2406,(R Z5151 u114 114),(R u65 Z840 65)⟩,⟨(R Z1124 u94 94),(R u62 (R u57 Z2970 57) 62),(R (R Z5363 u26 26) u90 90),(R Z1124 u94 94)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1819,Z3831,(R Z5766 u124 124)⟩,⟨Z629,(R u57 Z2089 57),(R Z4484 u100 100),(R Z7641 u52 52)⟩,⟨Z942,(R u57 Z2515 57),(R Z5290 u124 124),Z942⟩,⟨Z1201,Z3353,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1201⟩⟩,⟨⟨(R Z296 u72 72),Z1908,Z3874,Z6633⟩,⟨(R Z675 u46 46),Z2243,(R (R (R Z4940 u26 26) u90 90) u100 100),(R Z675 u46 46)⟩,⟨(R Z1018 u92 92),(R Z2744 u54 54),(R (R (R (R Z5325 u26 26) u90 90) u91 91) u124 124),(R Z1018 u92 92)⟩,⟨(R u28 Z1401 28),Z3545,(R (R (R Z5415 u26 26) u90 90) u124 124),(R u28 Z1401 28)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u95 Z1595 95) 127),Z3722,(R (R Z5589 u100 100) u107 107)⟩,⟨(R u65 Z424 65),Z1969,(R (R Z4260 u26 26) u90 90),Z7064⟩,⟨(R Z781 u12 12),(R u126 Z2377 126),(R (R (R Z5082 u26 26) u90 90) u114 114),(R Z781 u12 12)⟩,⟨Z1077,Z2916,(R (R Z5349 u26 26) u90 90),Z1077⟩⟩,⟨⟨(R u65 Z68 65),Z1729,Z3789,(R (R Z5705 u100 100) u124 124)⟩,⟨(R u76 Z583 76),Z2046,(R (R Z4297 u26 26) u90 90),(R Z7510 u52 52)⟩,⟨Z871,(R (R Z2477 u46 46) u64 64),(R (R (R Z5196 u26 26) u90 90) u100 100),Z871⟩,⟨(R u7 Z1132 7),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1825,Z3839,(R Z5784 u124 124)⟩,⟨Z644,(R Z2161 u46 46),(R Z4626 u114 114),(R Z7725 u52 52)⟩,⟨Z970,(R (R Z2582 u52 52) u54 54),(R (R (R Z5313 u26 26) u90 90) u91 91),Z970⟩,⟨Z1213,Z3384,(R (R (R Z5395 u26 26) u90 90) u124 124),Z1213⟩⟩,⟨⟨(R u7 Z317 7),Z1919,Z3878,(R Z6861 u52 52)⟩,⟨Z687,Z2248,(R (R Z4944 u26 26) u90 90),Z687⟩,⟨(R Z1022 u92 92),(R (R Z2769 u119 119) u125 125),(R (R Z5330 u26 26) u90 90),(R Z1022 u92 92)⟩,⟨Z1453,Z3595,(R (R Z5462 u91 91) u124 124),Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1623 28),Z3738,(R Z5630 u124 124)⟩,⟨(R u76 Z470 76),Z1976,(R (R Z4264 u26 26) u90 90),(R Z7270 u52 52)⟩,⟨(R u76 Z791 76),(R u126 Z2386 126),(R Z5095 u91 91),(R u76 Z791 76)⟩,⟨Z1082,(R u57 Z2935 57),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1082⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1761 u100 100) u114 114),Z3806,(R Z5730 u124 124)⟩,⟨(R (R u76 Z593 76) u92 92),Z2059,(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z7576 u52 52)⟩,⟨Z891,Z2498,(R (R Z5201 u26 26) u90 90),Z891⟩,⟨(R u71 Z1158 71),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1871,Z3859,(R Z5833 u124 124)⟩,⟨Z651,(R (R Z2187 u105 105) u122 122),(R Z4682 u114 114),(R Z7813 u52 52)⟩,⟨(R u28 Z981 28),(R (R Z2637 u52 52) u59 59),(R (R (R Z5317 u26 26) u90 90) u91 91),(R u28 Z981 28)⟩,⟨Z1223,Z3455,(R (R (R (R Z5403 u26 26) u90 90) u114 114) u115 115),Z1223⟩⟩,⟨⟨(R u71 Z329 71),Z1923,(R Z4076 u100 100),Z6909⟩,⟨(R Z703 u94 94),Z2256,(R (R Z4948 u26 26) u90 90),(R Z703 u94 94)⟩,⟨Z1038,(R u126 Z2806 126),(R (R (R Z5335 u26 26) u90 90) u115 115),Z1038⟩,⟨(R u95 Z1487 95),Z3658,(R Z5522 u100 100),(R u95 Z1487 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 Z1515 62),Z3707,Z5543⟩,⟨(R u7 Z336 7),(R (R Z1950 u46 46) u54 54),(R Z4154 u107 107),(R Z6957 u52 52)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z2316 u46 46),(R (R Z5074 u26 26) u90 90),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1062,(R Z2821 u114 114),(R (R Z5342 u26 26) u90 90),Z1062⟩⟩,⟨⟨(R u1 Z41 1),(R u65 Z1698 65),Z3762,(R Z5665 u100 100)⟩,⟨Z484,(R u71 Z2010 71),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z7292 u52 52) u119 119)⟩,⟨(R Z808 u72 72),(R u126 Z2394 126),(R (R Z5132 u100 100) u114 114),(R Z808 u72 72)⟩,⟨Z1118,(R u57 Z2946 57),(R (R (R Z5359 u26 26) u90 90) u100 100),Z1118⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1813 u100 100) u107 107),Z3828,(R Z5754 u107 107)⟩,⟨Z599,(R Z2080 u72 72),(R Z4360 u91 91),(R Z7628 u52 52)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2506 u128 128),Z5258,(R (R Z916 u90 90) u114 114)⟩,⟨Z1182,Z3335,(R (R (R Z5380 u26 26) u90 90) u124 124),Z1182⟩⟩,⟨⟨Z293,Z1900,Z3866,(R Z6095 u52 52)⟩,⟨Z657,(R Z2212 u59 59),(R (R (R Z4937 u26 26) u90 90) u91 91),(R Z7844 u52 52)⟩,⟨Z1008,Z2719,(R (R (R (R Z5322 u26 26) u90 90) u91 91) u115 115),Z1008⟩,⟨(R u28 Z1344 28),Z3491,(R (R (R (R Z5410 u26 26) u90 90) u115 115) u124 124),(R u28 Z1344 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 (R u95 Z1588 95) 127),Z3713,Z5559⟩,⟨(R u1 Z398 1),Z1959,(R (R Z4192 u26 26) u90 90),(R Z6990 u52 52)⟩,⟨Z758,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R Z5078 u26 26) u90 90),Z758⟩,⟨Z1073,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z5346 u26 26) u90 90) u114 114),Z1073⟩⟩,⟨⟨(R u65 Z64 65),Z1724,Z3778,(R (R Z5673 u100 100) u107 107)⟩,⟨(R (R Z545 u91 91) u107 107),Z2041,(R (R Z4288 u26 26) u90 90),(R Z7421 u52 52)⟩,⟨(R u65 Z843 65),Z2408,(R (R (R Z5193 u26 26) u90 90) u91 91),(R u65 Z843 65)⟩,⟨(R Z1126 u94 94),(R u62 (R u57 Z2971 57) 62),(R (R Z5365 u26 26) u90 90),(R Z1126 u94 94)⟩⟩,⟨⟨Z194,Z1820,Z3833,(R Z5768 u114 114)⟩,⟨Z631,(R u57 Z2095 57),(R Z4500 u100 100),(R Z7680 u52 52)⟩,⟨(R Z966 u115 115),(R u57 Z2516 57),(R Z5296 u124 124),(R Z966 u115 115)⟩,⟨Z1203,Z3372,(R (R (R (R Z5388 u26 26) u90 90) u107 107) u124 124),Z1203⟩⟩,⟨⟨(R Z297 u72 72),Z1909,Z3875,Z6673⟩,⟨(R Z676 u46 46),Z2244,(R (R Z4941 u26 26) u90 90),(R Z676 u46 46)⟩,⟨Z1019,Z2755,(R (R Z5327 u26 26) u90 90),Z1019⟩,⟨(R u28 Z1403 28),Z3589,(R (R Z5434 u91 91) u107 107),(R u28 Z1403 28)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 (R Z1600 u91 91) 95),Z3733,(R Z5591 u100 100)⟩,⟨(R (R Z436 u89 89) u105 105),Z1971,(R (R Z4261 u26 26) u90 90),Z7078⟩,⟨(R Z783 u12 12),(R u126 Z2380 126),(R (R Z5085 u26 26) u90 90),(R Z783 u12 12)⟩,⟨Z1078,(R (R Z2925 u119 119) u128 128),(R (R (R Z5350 u26 26) u90 90) u124 124),Z1078⟩⟩,⟨⟨(R u65 Z70 65),Z1743,Z3801,Z5713⟩,⟨(R u76 Z585 76),Z2047,(R (R Z4298 u26 26) u90 90),(R Z7520 u52 52)⟩,⟨Z877,(R (R Z2480 u46 46) u64 64),(R (R Z5197 u26 26) u90 90),Z877⟩,⟨(R u7 Z1139 7),(R u62 (R u57 Z3131 57) 62),(R (R Z5369 u26 26) u90 90),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1829,Z3840,(R (R Z5794 u107 107) u124 124)⟩,⟨Z646,(R Z2162 u46 46),(R Z4628 u114 114),Z7799⟩,⟨(R u28 Z972 28),(R Z2585 u54 54),(R (R (R Z5314 u26 26) u90 90) u91 91),(R u28 Z972 28)⟩,⟨Z1217,Z3385,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1217⟩⟩,⟨⟨(R u71 Z324 71),Z1920,Z3879,(R Z6867 u52 52)⟩,⟨(R Z699 u94 94),Z2250,(R (R Z4945 u26 26) u90 90),(R Z699 u94 94)⟩,⟨Z1023,(R (R Z2770 u113 113) u125 125),(R (R Z5332 u26 26) u90 90),Z1023⟩,⟨(R Z1469 u31 31),Z3596,(R (R Z5471 u91 91) u124 124),(R Z1469 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1630 u31 31) u64 64),Z3739,(R Z5648 u124 124)⟩,⟨Z473,Z1977,(R (R (R Z4266 u26 26) u90 90) u100 100),Z7273⟩,⟨(R u76 Z796 76),(R u126 Z2388 126),(R Z5118 u107 107),(R u76 Z796 76)⟩,⟨Z1087,(R u57 Z2936 57),(R (R (R Z5355 u26 26) u90 90) u100 100),Z1087⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1762 u100 100) u114 114),Z3808,(R Z5736 u124 124)⟩,⟨(R (R u76 Z595 76) u92 92),Z2064,(R (R (R Z4308 u26 26) u90 90) u124 124),(R Z7586 u52 52)⟩,⟨Z902,(R (R Z2501 u111 111) u128 128),(R (R (R Z5202 u26 26) u90 90) u114 114),Z902⟩,⟨(R u95 (R u71 Z1163 71) 95),(R u126 Z3207 126),(R (R Z5374 u26 26) u90 90),(R u95 (R u71 Z1163 71) 95)⟩⟩,⟨⟨Z247,Z1879,Z3860,(R Z5850 u124 124)⟩,⟨Z652,(R Z2188 u122 122),(R Z4724 u124 124),(R Z7814 u119 119)⟩,⟨Z982,(R (R (R (R Z2713 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),Z982⟩,⟨Z1226,Z3456,(R (R (R Z5404 u26 26) u90 90) u114 114),Z1226⟩⟩,⟨⟨(R u71 Z330 71),Z1925,Z4084,Z6924⟩,⟨(R Z704 u94 94),Z2259,(R (R Z4949 u26 26) u90 90),(R Z704 u94 94)⟩,⟨Z1046,(R u126 Z2807 126),(R (R Z5336 u26 26) u90 90),Z1046⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3671,(R Z5525 u100 100),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z1516 62),Z3708,Z5544⟩,⟨(R u7 Z339 7),Z1952,(R Z4172 u115 115),(R Z6969 u52 52)⟩,⟨(R u71 Z742 71),(R Z2318 u46 46),(R (R Z5075 u26 26) u90 90),(R u71 Z742 71)⟩,⟨Z1067,Z2826,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1067⟩⟩,⟨⟨(R u1 Z43 1),Z1712,Z3763,(R Z5669 u100 100)⟩,⟨(R Z491 u90 90),(R u71 Z2016 71),(R (R Z4282 u26 26) u90 90),Z7303⟩,⟨(R u1 Z817 1),Z2396,Z5138,(R u1 Z817 1)⟩,⟨Z1121,(R (R u57 Z2948 57) u59 59),(R (R (R Z5360 u26 26) u90 90) u100 100),Z1121⟩⟩,⟨⟨Z141,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3829,(R (R Z5755 u107 107) u114 114)⟩,⟨Z602,(R (R Z2082 u72 72) u100 100),(R Z4472 u100 100),(R (R Z7630 u52 52) u111 111)⟩,⟨Z926,(R u57 Z2509 57),(R Z5266 u124 124),Z926⟩,⟨Z1189,Z3337,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1189⟩⟩,⟨⟨(R Z294 u72 72),Z1903,Z3868,(R Z6441 u52 52)⟩,⟨Z658,(R Z2213 u59 59),(R (R Z4938 u26 26) u90 90),Z658⟩,⟨Z1015,(R Z2740 u54 54),(R (R (R Z5323 u26 26) u90 90) u91 91),Z1015⟩,⟨(R u28 Z1349 28),Z3503,(R (R Z5412 u26 26) u90 90),(R u28 Z1349 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u95 Z1589 95) 127),Z3716,(R Z5560 u114 114)⟩,⟨(R u65 Z415 65),Z1962,(R (R (R Z4254 u26 26) u90 90) u91 91),Z7010⟩,⟨Z774,(R (R Z2345 u111 111) u125 125),(R (R (R Z5079 u26 26) u90 90) u107 107),Z774⟩,⟨Z1075,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5347 u26 26) u90 90) u115 115),Z1075⟩⟩,⟨⟨(R u65 Z66 65),Z1726,Z3780,(R (R Z5691 u100 100) u124 124)⟩,⟨(R u76 Z579 76),Z2042,(R (R (R Z4290 u26 26) u90 90) u114 114),(R Z7466 u52 52)⟩,⟨(R u65 Z849 65),Z2454,(R (R Z5194 u26 26) u90 90),(R u65 Z849 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R Z5366 u26 26) u90 90),(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1822,Z3835,(R Z5772 u124 124)⟩,⟨Z632,(R Z2157 u46 46),(R Z4556 u107 107),(R Z7683 u52 52)⟩,⟨(R (R Z968 u91 91) u115 115),(R u57 Z2518 57),(R Z5308 u124 124),(R (R Z968 u91 91) u115 115)⟩,⟨Z1210,Z3373,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1210⟩⟩,⟨⟨Z298,Z1911,Z3876,(R Z6816 u52 52)⟩,⟨(R Z677 u46 46),Z2245,(R (R Z4942 u26 26) u90 90),(R Z677 u46 46)⟩,⟨(R Z1020 u92 92),(R (R (R Z2766 u113 113) u119 119) u125 125),(R (R (R Z5328 u26 26) u90 90) u100 100),(R Z1020 u92 92)⟩,⟨(R u28 Z1412 28),Z3591,(R Z5436 u91 91),(R u28 Z1412 28)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1606,Z3735,(R Z5618 u107 107)⟩,⟨Z440,Z1974,(R (R Z4262 u26 26) u90 90),(R Z7105 u52 52)⟩,⟨(R Z784 u12 12),(R u126 Z2382 126),(R (R (R Z5086 u26 26) u90 90) u124 124),(R Z784 u12 12)⟩,⟨Z1079,(R (R Z2926 u119 119) u128 128),(R (R (R Z5352 u26 26) u90 90) u100 100),Z1079⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1759 u100 100) u114 114),Z3803,Z5714⟩,⟨(R u76 Z587 76),Z2050,(R (R Z4299 u26 26) u90 90),(R Z7544 u52 52)⟩,⟨Z883,Z2491,(R (R Z5198 u26 26) u90 90),Z883⟩,⟨(R u7 Z1141 7),(R u62 Z3183 62),(R (R Z5370 u26 26) u90 90),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1831,Z3854,(R (R Z5796 u107 107) u114 114)⟩,⟨Z647,(R (R Z2183 u105 105) u122 122),Z4636,(R Z7801 u52 52)⟩,⟨(R u28 Z975 28),(R (R Z2586 u52 52) u54 54),(R (R (R (R Z5315 u26 26) u90 90) u91 91) u100 100),(R u28 Z975 28)⟩,⟨Z1219,Z3425,(R (R Z5399 u26 26) u90 90),Z1219⟩⟩,⟨⟨(R u71 Z325 71),Z1921,Z3881,(R Z6876 u52 52)⟩,⟨(R Z701 u94 94),Z2253,(R (R (R Z4946 u26 26) u90 90) u114 114),(R Z701 u94 94)⟩,⟨Z1025,(R (R (R Z2771 u113 113) u119 119) u125 125),(R (R Z5333 u26 26) u90 90),Z1025⟩,⟨(R Z1470 u31 31),Z3619,(R (R (R Z5479 u91 91) u107 107) u124 124),(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u95 Z1640 95),Z3759,(R Z5660 u100 100)⟩,⟨(R u76 Z477 76),(R u7 Z1981 7),(R (R Z4270 u26 26) u90 90),(R Z7275 u111 111)⟩,⟨(R u76 Z797 76),(R u126 Z2390 126),Z5120,(R u76 Z797 76)⟩,⟨Z1088,(R u57 Z2942 57),(R (R (R Z5356 u26 26) u90 90) u100 100),Z1088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1763 u114 114),Z3823,(R (R Z5741 u114 114) u124 124)⟩,⟨(R (R u76 Z596 76) u92 92),Z2070,(R Z4332 u91 91),Z7608⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z2503 u111 111) u128 128),(R (R Z5204 u26 26) u90 90),(R (R Z912 u90 90) u114 114)⟩,⟨(R u71 Z1167 71),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u71 Z1167 71)⟩⟩,⟨⟨Z267,Z1885,Z3861,Z6009⟩,⟨Z653,Z2200,(R (R Z4905 u26 26) u90 90),(R (R Z7817 u52 52) u119 119)⟩,⟨(R u28 Z984 28),(R (R (R Z2714 u114 114) u115 115) u124 124),(R (R (R Z5319 u26 26) u90 90) u91 91),(R u28 Z984 28)⟩,⟨(R Z1231 u72 72),Z3469,(R (R (R Z5405 u26 26) u90 90) u114 114),(R Z1231 u72 72)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1945 u46 46) u54 54),Z4108,Z6928⟩,⟨(R u7 Z714 7),(R u76 Z2281 76),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u7 Z714 7)⟩,⟨Z1051,(R u126 Z2812 126),(R (R (R Z5338 u26 26) u90 90) u124 124),Z1051⟩,⟨(R u62 Z1504 62),Z3672,Z5532,(R u62 Z1504 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13384 ok13384)
