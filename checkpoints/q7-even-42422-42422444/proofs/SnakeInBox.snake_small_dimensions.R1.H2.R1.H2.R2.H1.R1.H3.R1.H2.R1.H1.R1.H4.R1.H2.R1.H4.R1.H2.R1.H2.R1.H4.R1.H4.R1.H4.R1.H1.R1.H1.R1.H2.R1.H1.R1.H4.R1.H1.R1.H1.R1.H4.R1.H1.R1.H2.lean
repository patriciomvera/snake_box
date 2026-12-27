import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702633044) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1026926278626541632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 963875880487796800) (lf 16040714443) (lf 16040714443)) (node (lf 9445818464106941382832) (lf 7969786154746709934100) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 954868679756480552) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248486510676) (lf 8486511200076538052698) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056413) (lf 1071984265803972646) (lf 2056413) (lf 2056413))) (node (node (lf 1220755) (lf 105562176831552) (lf 1220755) (lf 1220755)) (node (lf 4094124077) (lf 7896161321232462676012) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195727) (lf 1130494776270176282) (lf 123710025195727) (lf 123710025195727)) (lf 3391789)) (node (node (lf 1302683) (lf 1080989263955099748) (lf 1302683) (lf 1302683)) (node (lf 14564253893) (lf 8855446061760190873654) (lf 14564253893) (lf 14564253893)) (node (lf 136905372803303) (lf 138002266832970) (lf 136905372803303) (lf 136905372803303)) (lf 3424613))) (node (node (node (lf 1597575) (lf 136349911933048) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1035945572509204566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 8855464081656258527296) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 7231871359099246788634) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 1026920779927552054) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 1026938369496236072) (lf 3691405331) (lf 3691405331)) (node (lf 16711885013) (lf 1035951066711900256) (lf 16711885013) (lf 16711885013)) (node (lf 1157561459784024256) (lf 1071957878195994672) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559295) (lf 8855446056262632734764) (lf 17248559295) (lf 17248559295)) (node (lf 123710025179345) (lf 1130514568150859812) (lf 123710025179345) (lf 123710025179345)) (lf 3375425)) (node (node (lf 1286289) (lf 136348770959466) (lf 1286289) (lf 1286289)) (node (lf 1044953874766020804) (lf 1116998268757737530) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1941613) (lf 1130525566220091472) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 9463472261) (lf 125351036780551) (lf 9463472261) (lf 9463472261)) (node (lf 90673421184014633310388236) (lf 125354795417700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632900) (lf 9150566961834990714964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974935) (lf 1044928583044513828) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 117657073008698) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289686) (lf 1117018059967332392) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956933029675210) (lf 1130496974085505032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 130854635896942) (lf 3260681) (lf 3260681))) (node (node (lf 1220745) (lf 117657073172566) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 1026920777309962294) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 138001058709546) (lf 15504007331) (lf 15504007331)) (lf 3375437)) (node (node (lf 11476967587) (lf 864785696924631084) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 1008926169741606970) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 891813890416492552) (lf 7584211051) (lf 7584211051)) (lf 3539321))) (node (node (node (lf 1368199) (lf 864785690750451723) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 1116987273641295912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 9150566962934502342742) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307144792) (lf 8781442903887011250214) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5570256915) (lf 136347495383051) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 963864884029112364) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1130517865075179532) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 936859785918808138) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 1117012563684425818) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276495052932) (lf 9150539923744552026166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 1130522265537675312) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 11611185285) (lf 100066027978806) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1080990361923141690) (lf 5436465227) (lf 5436465227)) (node (lf 13577312605488510795824) (lf 828755799320117260) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539327)))) (node (node (node (node (lf 286727) (lf 117658214293590) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 1116998271174115392) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 8412697187890150195264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 855775198732140566) (lf 958547) (lf 958547))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491159056) (lf 1026926274868150312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136903762043093) (lf 1026940568922259546) (lf 136903762043093) (lf 136903762043093)) (node (lf 140754267504860) (lf 1044931881982099498) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14295408787) (lf 1080969471201902603) (lf 14295408787) (lf 14295408787)) (node (lf 12886466742) (lf 9150539918246993887276) (lf 12886466742) (lf 12886466742)) (node (lf 8265145767599913156766) (lf 138001461231642) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309873)) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 15638077639) (lf 9150620988537844842550) (lf 15638077639) (lf 15638077639)) (node (lf 16175145189) (lf 138003609010270) (lf 16175145189) (lf 16175145189)) (lf 3359079))) (node (node (node (lf 1335443) (lf 94567060045864) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1008926173768187994) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9150620994035402981440) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7969759136447480545306) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1080963973643681803) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1008926169741606952) (lf 12282388643) (lf 12282388643)) (node (lf 2040025) (lf 1117015860944126048) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 1071961176730878000) (lf 3227907) (lf 3227907))) (node (node (lf 14429708439) (lf 1080980468130512980) (lf 14429708439) (lf 14429708439)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 1130500274633703462) (lf 15101272273) (lf 15101272273)) (lf 3506497)) (node (node (lf 15101075613) (lf 94568469332008) (lf 15101075613) (lf 15101075613)) (node (lf 1044953874766020744) (lf 1026937269984591930) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7315742765) (lf 1130534363252768862) (lf 7315742765) (lf 7315742765)) (lf 3391859))) (node (node (node (lf 11074117765) (lf 126453166161960) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 136349911810154) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 8855446078252865290324) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 104465954013220) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 123154631229498) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 131948912394280) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1130514566271811592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 127556637884486) (lf 3244301) (lf 3244301))) (node (node (lf 14564139157) (lf 1117010363385823243) (lf 14564139157) (lf 14564139157)) (node (lf 8338874188302428700867) (lf 1116992771199549494) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426148) (lf 1130517867088445482) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178833)) (node (node (lf 12013854883) (lf 1008900885000749100) (lf 12013854883) (lf 12013854883)) (node (lf 5436432397) (lf 1080983764853276730) (lf 5436432397) (lf 5436432397)) (node (lf 7449960527) (lf 1071957875511640072) (lf 7449960527) (lf 7449960527)) (lf 3391869))) (node (node (node (lf 1188959098322862084) (lf 981879286095626284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154468903) (lf 1080963973643681832) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 8855446079352376918102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186360) (lf 909828290939273254) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 954868683447631936) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 94565114003500) (lf 1581241) (lf 1581241)) (node (lf 53332690034775) (lf 138001461182484) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 1071978769856446558) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 1035951068926492768) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736550504384708614) (lf 8486466144289054965814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407277777063) (lf 12752191605) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 1026915284114751620) (lf 117658213859386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 1117024657037197370) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 828759097855049740) (lf 132507192074417) (lf 132507192074417)) (lf 94568469331979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125354795688036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 1026937273742819412) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396716473473078771728) (lf 9150566950839874437184) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811091) (lf 999900282413105174) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 963870385144250422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607889) (lf 963886874261880872) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272279) (lf 9150621008329054142554) (lf 15101272279) (lf 15101272279)) (node (lf 25636552798) (lf 1044946175633473578) (lf 25636552798) (lf 25636552798))) (node (node (lf 14295408773) (lf 963886877550231636) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 9150548925446248644652) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 1130517866014703642) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522871)) (node (node (lf 14966579351) (lf 1080990363466727526) (lf 14966579351) (lf 14966579351)) (node (lf 14564335813) (lf 954868679756480570) (lf 14564335813) (lf 14564335813)) (node (lf 61030211084331) (lf 1130517868967493702) (lf 61030211084331) (lf 61030211084331)) (lf 3391851))) (node (node (node (lf 1089541) (lf 3892641803) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 1080983767806247002) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698602707) (lf 8412679184486756958292) (lf 14698602707) (lf 14698602707)) (node (lf 958565) (lf 104465953931290) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 1302667) (lf 1302667)) (node (lf 12349489316) (lf 1080983764853276712) (lf 12349489316) (lf 12349489316)) (node (lf 52232909840411) (lf 1080989262411546724) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 1071984266475061296) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551422750854) (lf 981902375571374166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 1080958476085968940) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 15101075601) (lf 117658213859368) (lf 15101075601) (lf 15101075601)) (node (lf 7181393995) (lf 1117009263874179130) (lf 7181393995) (lf 7181393995)) (node (lf 893029) (lf 828753600028393480) (lf 893029) (lf 893029)) (lf 3539315))) (node (node (node (lf 13221798021) (lf 131950724382760) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 954857684640038952) (lf 97318390243469) (lf 97318390243469)) (node (lf 990909030104334484) (lf 9150611997831264501844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 6494019617145101828134) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 126450682773515) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761947) (lf 1130493675819008012) (lf 761947) (lf 761947)) (node (lf 3260687) (lf 127557308973136) (lf 3260687) (lf 3260687))) (node (node (lf 14564139145) (lf 1035947770123173978) (lf 14564139145) (lf 14564139145)) (node (lf 11953940565910645915652) (lf 8265006136212335362102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497435301) (lf 101166881873968) (lf 130307497435301) (lf 130307497435301)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 1080958479038808108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436383245) (lf 123152416636986) (lf 5436383245) (lf 5436383245)) (node (lf 131957436235982) (lf 828744804203675660) (lf 131957436235982) (lf 131957436235982)) (lf 3506557))) (node (node (node (lf 1187977) (lf 1035922479140667403) (lf 1187977) (lf 1187977)) (node (lf 35737416622121) (lf 117653516009512) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 9150611998930776129622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 127555698212902) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 981890281211904064) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 7896071249239915102252) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338079) (lf 1130500273559961622) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 1044953874362466378) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 1080987063388209163) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036163) (lf 8265123229802647207990) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394278) (lf 138002669437008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 88858040197222780681601030) (lf 126454307012666) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 8486457142587358347328) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 127555697999884) (lf 132507057660081) (lf 132507057660081)) (lf 100066028249142)))) (node (node (node (node (lf 1335429) (lf 10470121578) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 1117009266290393172) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670224) (lf 8855446067257749012544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056439) (lf 1044953870872805398) (lf 2056439) (lf 2056439))) (node (node (lf 90119) (lf 1008906381149601846) (lf 90119) (lf 90119)) (node (lf 1080969475564863632) (lf 1035944469373550632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 8486529217773582450784) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 909828291610361904) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295474325) (lf 1008922874092453972) (lf 14295474325) (lf 14295474325)) (node (lf 175926223011888) (lf 9150566939844758159404) (lf 175926223011888) (lf 175926223011888)) (node (lf 12986944728738600517712) (lf 1130494776941264932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473723)) (node (node (lf 15100797085) (lf 1117019159478976523) (lf 15100797085) (lf 15100797085)) (node (lf 14564237449) (lf 1026926274868150330) (lf 14564237449) (lf 14564237449)) (node (lf 13355938164705535475754) (lf 1130517869235929162) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539307))) (node (node (node (lf 4630585349) (lf 116557292929064) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 123155772162144) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 936853186433122330) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 116553870163979) (lf 1695903) (lf 1695903)) (node (lf 12349374612) (lf 1080987063388209192) (lf 12349374612) (lf 12349374612)) (node (lf 12765561280206010400794) (lf 1117019159479009382) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3383707) (lf 114361961480272) (lf 3383707) (lf 3383707))) (node (node (lf 1237129) (lf 1035945571099918422) (lf 1237129) (lf 1237129)) (node (lf 6644392003) (lf 954863182198292534) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 138004279902246) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 2885984291) (lf 131951865233448) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1035945568885194810) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 828755799051681800) (lf 16175177901) (lf 16175177901)) (lf 3424633))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1026915279751708712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 1117009263874359380) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 7305703377987562766374) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 131950455947322) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 819749697295401004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 138001058463756) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1071978769453793374) (lf 3195157) (lf 3195157))) (node (node (lf 10404368998033136959498) (lf 119856096428122) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369674949) (lf 8043735279319965663286) (lf 15369674949) (lf 15369674949)) (node (lf 1062975421309026468) (lf 1130511270421233712) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490133)) (node (node (lf 10773096719422698307588) (lf 954863187030343734) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124504285802479628) (lf 125351439925306) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 352267) (lf 1080958477629521964) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 126450682773544) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1080981565830152278) (lf 66526426882133) (lf 66526426882133)) (node (lf 761917) (lf 127556100866086) (lf 761917) (lf 761917))) (node (node (lf 151734014066692) (lf 1026926277217255488) (lf 151734014066692) (lf 151734014066692)) (node (lf 1414163272302936090) (lf 8486367059599694495788) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376054863) (lf 1130514567211335702) (lf 6376054863) (lf 6376054863)) (lf 3522857)) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 9150566945342316298294) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 130854232694894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 88859811120685952352403462) (lf 954868684588482624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 8043744292016778559552) (lf 14966989007) (lf 14966989007)) (node (lf 9445818464107210014928) (lf 828753600833699860) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 105563586355264))))) (node (node (node (node (node (lf 155653) (lf 116558702215179) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 1035933477881299008) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972615) (lf 8855401031261475225664) (lf 14966972615) (lf 14966972615)) (node (lf 9445818463007429755056) (lf 828747003898052630) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1663115) (lf 100059450884107) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 963875879145439272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549304248956297302) (lf 1008926170412744794) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105581) (lf 828759099868315690) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 105560230330379) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099727) (lf 1130496975293464602) (lf 122610245099727) (lf 122610245099727)) (lf 3457325)) (node (node (lf 1302679) (lf 1080989262411497483) (lf 1302679) (lf 1302679)) (node (lf 15637995717) (lf 9150593966940080570422) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 138002669486160) (lf 16175145191) (lf 16175145191)) (lf 3457381))) (node (node (node (lf 1204363) (lf 136349911810059) (lf 1204363) (lf 1204363)) (node (lf 11544125578) (lf 117658214023254) (lf 11544125578) (lf 11544125578)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 828755800259641370) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 1499315) (lf 1035945568885194792) (lf 1499315) (lf 1499315)) (node (lf 16711950553) (lf 8855473106447699329120) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 882809992380973104) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 116557293109332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526449) (lf 9150593961442522431532) (lf 12953526449) (lf 12953526449)) (node (lf 15101321425) (lf 1130525563267301412) (lf 15101321425) (lf 15101321425)) (lf 3408193)) (node (node (lf 1581213) (lf 1117024658043895920) (lf 1581213) (lf 1581213)) (node (lf 972891882010476680) (lf 963886874261880890) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584194667) (lf 138004280246352) (lf 7584194667) (lf 7584194667)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 125353386082344) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 1080989265364385892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 8412724220483030745172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974903) (lf 828759099465662500) (lf 974903) (lf 974903))) (node (node (lf 5435957261) (lf 119852807700491) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 126450951569448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 138001058430984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 127556503666756) (lf 3326217) (lf 3326217))) (node (node (lf 1515669) (lf 1080981567373705302) (lf 1515669) (lf 1515669)) (node (lf 13624729795) (lf 1035927976698921014) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 138001461362730) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391821)) (node (node (lf 12013838499) (lf 954857689472204844) (lf 12013838499) (lf 12013838499)) (node (lf 5436432453) (lf 1026940568519524410) (lf 5436432453) (lf 5436432453)) (node (lf 7584211047) (lf 909828288926007304) (lf 7584211047) (lf 7584211047)) (lf 3187075))) (node (node (node (lf 1630343) (lf 954857688062918700) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 981884780365135912) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 8412724221582542372950) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 104465954029606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 136348770959418) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 1008900880973905964) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 1130525561656688652) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 972888582937837642) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 1026943869403299936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 8043744286519220420662) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1130525564072607792) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 15369347237) (lf 1116992773615976502) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 1117019159478976570) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792527724592) (lf 855777397084340236) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 105562176487435)))) (node (node (node (node (lf 286739) (lf 119857237549146) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 963886878959517780) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 8486484164185122619456) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 8781442895090918227990) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 954863185621057590) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645356941328) (lf 1035933474257109032) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14564384981) (lf 9150612001129799385178) (lf 14564384981) (lf 14564384981)) (node (lf 7986864223) (lf 104465954062378) (lf 7986864223) (lf 7986864223))) (node (node (lf 1286293) (lf 1116998269764829248) (lf 1286293) (lf 1286293)) (node (lf 12886466718) (lf 8265105209906579554348) (lf 12886466718) (lf 12886466718)) (node (lf 1008928926708973726) (lf 1130511268944838682) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359031)) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 1080963973644107830) (lf 14027382921) (lf 14027382921)) (node (lf 16712016101) (lf 16846225598) (lf 16712016101) (lf 16712016101)) (lf 3424615))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1026940572277702746) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1080969471202246720) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8191120065332397817882) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1080963975456096310) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1026940568519524392) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 9150666047623862812768) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 1044943977012838448) (lf 3252619) (lf 3252619))) (node (node (lf 14429905047) (lf 1117009264881107028) (lf 14429905047) (lf 14429905047)) (node (lf 4765294659) (lf 1035922479409578028) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 138001058676774) (lf 17248821457) (lf 17248821457)) (lf 3522881)) (node (node (lf 1581201) (lf 10469457960) (lf 1581201) (lf 1581201)) (node (lf 1044953874766004360) (lf 1035944469373550650) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 7584194661) (lf 828744803935240200) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 13221601413) (lf 7113867275) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1117024659453182064) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573217476) (lf 9150593983432754987092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130791) (lf 882806693040783396) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 125353386082362) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 136347495776296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1130517864806744072) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 972888582535184458) (lf 3162383) (lf 3162383))) (node (node (lf 1515657) (lf 1117010364661170262) (lf 1515657) (lf 1515657)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1130525563669954602) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)) (node (node (lf 15235080355) (lf 1026915283510263852) (lf 15235080355) (lf 15235080355)) (node (lf 5033730061) (lf 1117012562409111610) (lf 5033730061) (lf 5033730061)) (node (lf 132507192058063) (lf 7969903241739952013320) (lf 132507192058063) (lf 132507192058063)) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 1008900883591462956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 1116992771199516712) (lf 7449468971) (lf 7449468971)) (node (lf 8191327264458147414166) (lf 9150593984532266614870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 936849888703545382) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403111059) (lf 963875882433953856) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1080958476085575724) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 1130488178931875862) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 1044953874094030918) (lf 3244315) (lf 3244315))) (node (node (lf 10537361557) (lf 123154362876000) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511622) (lf 963870382929657910) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108608413863) (lf 16845881528) (lf 128108608413863) (lf 128108608413863)) (lf 3539291)) (node (node (lf 1368103) (lf 119857237147706) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 7896161332227578953792) (lf 6375989323) (lf 6375989323)) (node (lf 141303419363505) (lf 1044931879968833548) (lf 141303419363505) (lf 141303419363505)) (lf 94568470110252)))) (node (node (node (node (lf 1106053) (lf 126454307283046) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1035944472997576788) (lf 1400875) (lf 1400875)) (node (lf 16174948559) (lf 8412724209487914467392) (lf 16174948559) (lf 16174948559)) (node (lf 811059) (lf 127555698081814) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 981884783385329718) (lf 139275) (lf 139275)) (node (lf 105564995944592) (lf 981901273039798312) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885015) (lf 1080983764853407834) (lf 16711885015) (lf 16711885015)) (node (lf 25636487262) (lf 1044957170749915178) (lf 25636487262) (lf 25636487262))) (node (node (lf 1745045) (lf 963886877818667092) (lf 1745045) (lf 1745045)) (node (lf 175926223011888) (lf 8412697176895033917484) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 14966841503) (lf 1080990361923141643) (lf 14966841503) (lf 14966841503)) (node (lf 15638077637) (lf 963875879145439290) (lf 15638077637) (lf 15638077637)) (node (lf 61030076801067) (lf 1130525565549002822) (lf 61030076801067) (lf 61030076801067)) (lf 3441003))) (node (node (node (lf 872488965) (lf 9328607272) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 1117012564825276506) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 909828290133966874) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 105562176487482) (lf 1695883) (lf 1695883)) (node (lf 12349489300) (lf 1117012562409111592) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625001034) (lf 1117018059967381604) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3449251) (lf 107764891713604) (lf 3449251) (lf 3449251))) (node (node (lf 1237141) (lf 1008923973335646294) (lf 1237141) (lf 1237141)) (node (lf 5570617411) (lf 1116987273641803820) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 1130517866820010022) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 1008911880251736208) (lf 119857237147688) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 99740291233317385788735498) (lf 981902372551442490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 7969741112153366380552) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 136348502523944) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 963864884028997672) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573102740) (lf 8855473099850629562452) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1450129) (lf 126453166161978) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 7822239236948668891180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1130494775330652172) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 999917876880851032) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 1035947767908483083) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14295802051) (lf 8412580088802280210486) (lf 14295802051) (lf 14295802051)) (node (lf 1062977070778040516) (lf 138001058758704) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391829)) (node (node (lf 1351717) (lf 1116987276057837612) (lf 1351717) (lf 1351717)) (node (lf 6241787917) (lf 1080987063388209210) (lf 6241787917) (lf 6241787917)) (node (lf 16108085454) (lf 6272586616372495335436) (lf 16108085454) (lf 16108085454)) (lf 3539325))) (node (node (node (lf 1138699) (lf 1035922481624170540) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 119852807700520) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 1035945569153761366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958525) (lf 1071957877524906022) (lf 958525) (lf 958525))) (node (node (lf 14161240211) (lf 1008911878707740736) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 8043645201829859950636) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087639) (lf 138001058545686) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 1044957172897398858) (lf 3227943) (lf 3227943))) (node (node (lf 10537312397) (lf 1117015861950873696) (lf 10537312397) (lf 10537312397)) (node (lf 15503777987) (lf 8412697182392592056374) (lf 15503777987) (lf 15503777987)) (node (lf 8781695141208057757862) (lf 138003608961118) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 10469851194) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 954868681233039424) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314385) (lf 909831587729326092) (lf 141303419314385) (lf 141303419314385)) (lf 10470088762)))) (node (node (node (node (lf 1597573) (lf 131951865421936) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 981902376980660310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8781623039076013375510) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 1008906378532012043) (lf 253963) (lf 253963)) (node (lf 131954281685136) (lf 1080980466318344232) (lf 131954281685136) (lf 131954281685136)) (node (lf 15101272277) (lf 1026943867457142880) (lf 15101272277) (lf 15101272277)) (node (lf 17248952545) (lf 972878686393663536) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295408773) (lf 1026937272333533268) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 8412724198492798189612) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 1130500274499485732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506491)) (node (node (lf 1581215) (lf 1117019160754192486) (lf 1581215) (lf 1581215)) (node (lf 15637979273) (lf 1035933474257109050) (lf 15637979273) (lf 15637979273)) (node (lf 13355938164705535279146) (lf 1130525565817438282) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 117656804573224) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1080987066341130336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7674755346455666966554) (lf 8121147479) (lf 8121147479))) (node (node (lf 927828394321723526) (lf 116557561364538) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1499191) (lf 1117015860944044072) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 9150666050922397696102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 118760007991384) (lf 3178761) (lf 3178761))) (node (node (lf 1515671) (lf 1035945568885194763) (lf 1515671) (lf 1515671)) (node (lf 13356277955) (lf 963870381587251254) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1071947978631921702) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 2886000675) (lf 136349911810088) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 117654858416186) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 828759097586614280) (lf 15906676909) (lf 15906676909)) (lf 3449251))) (node (node (node (lf 581639) (lf 94561892663307) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1035922479140667432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 9150666041026793046100) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 7453277330577507614758) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 131948912001035) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8855256905078282829868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 138001461116940) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 130857454469230) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897410068490) (lf 1080983764853276683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989)) (node (lf 1062977070777794724) (lf 1130512369932877872) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490135)) (node (node (lf 11611185315) (lf 981884784794615862) (lf 11611185315) (lf 11611185315)) (node (lf 12249124504285399777292) (lf 1080989262411497530) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 62129856716849) (lf 1044925282898968588) (lf 62129856716849) (lf 62129856716849)) (lf 3441023))) (node (node (node (lf 614411) (lf 1080958476085461003) (lf 614411) (lf 614411)) (node (lf 35737416572945) (lf 7114014760) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 1117010363385987158) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711431637323710524) (lf 1071961176059789350) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1243039678052057092) (lf 1026926274868150283) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11584825526706189451290) (lf 864785693569187884) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376054815) (lf 1130517865746268182) (lf 6376054815) (lf 6376054815)) (lf 3162411)) (node (node (lf 2080595991) (lf 1035953265466703883) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 8412724203990356328502) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 138004682702958) (lf 132506789404901) (lf 132506789404901)) (lf 3514795)) (node (node (lf 127005875298467) (lf 963875883843240000) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 8265105220901695832128) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107210014896) (lf 7231871355800711905300) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 105563585773579))))) (node (node (node (node (node (lf 286725) (lf 116558702665812) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 105563586117696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 974965) (lf 6494001593950499291158) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 100064886734902) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 981890277923356712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 9150593986731289870426) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105565) (lf 855780697632538666) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 105562445267008) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372703) (lf 8486457131592242069548) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099679) (lf 1130500273828397082) (lf 122610245099679) (lf 122610245099679)) (lf 3178801)) (node (node (lf 1564831) (lf 1080989264223535204) (lf 1564831) (lf 1564831)) (node (lf 13356277897) (lf 1026920777712959542) (lf 13356277897) (lf 13356277897)) (node (lf 16712016103) (lf 138003206357080) (lf 16712016103) (lf 16712016103)) (lf 3506533))) (node (node (node (lf 1335435) (lf 136349911965816) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 1080981568782991446) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 1035933474525855808) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 855777398023864346) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 100064887128118) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 1080981565829988392) (lf 1466531) (lf 1466531)) (node (lf 1843417) (lf 9150621011627589025888) (lf 1843417) (lf 1843417)) (node (lf 3187075) (lf 972881984928546864) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 116555346771979) (lf 14429642899) (lf 14429642899)) (node (lf 17248559281) (lf 1026915280154820652) (lf 17248559281) (lf 17248559281)) (node (lf 15101305049) (lf 1130534359360454692) (lf 15101305049) (lf 15101305049)) (lf 3440961)) (node (node (lf 1843357) (lf 1117024657037197323) (lf 1843357) (lf 1843357)) (node (lf 1044949476048404616) (lf 981901273039798330) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315742821) (lf 1130534362313244752) (lf 7315742821) (lf 7315742821)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 125353654517800) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238057828838834188) (lf 1117018062383415396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 8486511196778003169364) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 855780697229885476) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 119856096297018) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1080990361923141672) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 138001461084168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 972886383511928902) (lf 3178765) (lf 3178765))) (node (node (lf 1777813) (lf 1080981565829988363) (lf 1777813) (lf 1777813)) (node (lf 14161633475) (lf 100062672142390) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 15235063971) (lf 963864888726962220) (lf 15235063971) (lf 15235063971)) (node (lf 6241787979) (lf 1035947767908483130) (lf 6241787979) (lf 6241787979)) (node (lf 7584210991) (lf 972878683709308936) (lf 7584210991) (lf 7584210991)) (lf 3219847))) (node (node (node (lf 1122313) (lf 954857684640038923) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1035927976698888232) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068487) (lf 8486511197877514797142) (lf 135804653068487) (lf 135804653068487)) (node (lf 136904835801273) (lf 882806693175001126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 954868683179196480) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1026915279751823404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927827197329564) (lf 1130534357749841932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326231) (lf 999917877283504216) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 1035951068658057312) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12027664488512300269574) (lf 8265105215404137693238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208400238163494748198) (lf 138004279984176) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 125905692565637) (lf 105563585773626) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 131948912394298) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 7231889365801174908940) (lf 132507192107185) (lf 132507192107185)) (lf 10470088744)))) (node (node (node (node (lf 548883) (lf 123155772432480) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 981901277469032532) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096337) (lf 981890278997311552) (lf 7584096337) (lf 7584096337)) (node (lf 974931) (lf 104465953898518) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 954863185889493046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 1080969471201902632) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272279) (lf 1035947768177016922) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652382) (lf 936849888971980842) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14295474325) (lf 1116998268757737483) (lf 14295474325) (lf 14295474325)) (node (lf 105565935550622) (lf 8486466138791496826924) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 1130512368456482842) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408183)) (node (node (lf 14966579355) (lf 126450951569419) (lf 14966579355) (lf 14966579355)) (node (lf 15638143175) (lf 1116992771199942710) (lf 15638143175) (lf 15638143175)) (node (lf 16712081641) (lf 138004682752110) (lf 16712081641) (lf 16712081641)) (lf 3457383))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 33538393350187) (lf 1035947771532460122) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916739) (lf 1116998268758081600) (lf 14295916739) (lf 14295916739)) (node (lf 1126035161941164210) (lf 1044928582373425178) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 1035947767908483112) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278171) (lf 8855473108646722584676) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 8781541988576371720240) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532435) (lf 1117009263874179083) (lf 118208171532435) (lf 118208171532435)) (node (lf 5033730115) (lf 8855473077860397006892) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191888) (lf 138001461329958) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3547567)) (node (node (lf 1843345) (lf 105563585773608) (lf 1843345) (lf 1843345)) (node (lf 1663051) (lf 116555346772026) (lf 1663051) (lf 1663051)) (node (lf 925805) (lf 828752500516749320) (lf 925805) (lf 925805)) (lf 3473779))) (node (node (node (lf 11074183301) (lf 9329000488) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 94561892663336) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217428) (lf 1026937270387376212) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130775) (lf 127555698196516) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 125351036928011) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 1117024657037197352) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 1130525561388253192) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 127556906319946) (lf 3211535) (lf 3211535))) (node (node (lf 1777801) (lf 1008926169741606923) (lf 1777801) (lf 1777801)) (node (lf 6778560579) (lf 7896071254737473241142) (lf 6778560579) (lf 6778560579)) (node (lf 13134604257418382180388) (lf 138004279935018) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342673)) (node (node (lf 12013887651) (lf 1035922482765021228) (lf 12013887651) (lf 12013887651)) (node (lf 7315480589) (lf 1026943867054456890) (lf 7315480589) (lf 7315480589)) (node (lf 131957436235982) (lf 8781623031379431981064) (lf 131957436235982) (lf 131957436235982)) (lf 3441021))) (node (node (node (lf 1188972292932182022) (lf 1008900883859898412) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7449468967) (lf 105557411708968) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 8486529212276024311894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 972878685722574886) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013723795) (lf 981890280943468608) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 1116987273641410604) (lf 2039993) (lf 2039993)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 8781623065464292442182) (lf 3293467) (lf 3293467))) (node (node (lf 10537361549) (lf 123152416636939) (lf 10537361549) (lf 10537361549)) (node (lf 98531217821735768159698950) (lf 8855401025763917086774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 138001998348358) (lf 131407143297191) (lf 131407143297191)) (lf 3211615)) (node (node (lf 30239321546787) (lf 123155772080186) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 8265096213702441074752) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 104465953816588) (lf 132507191877809) (lf 132507191877809)) (lf 100066028216374)))) (node (node (node (node (lf 1138821) (lf 126454307012619) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 116558702395476) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079633) (lf 8486511185782886891584) (lf 16175079633) (lf 16175079633)) (node (lf 679987) (lf 999903580947988502) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 981884780365135883) (lf 253969) (lf 253969)) (node (lf 131954281685164) (lf 1008922871206674472) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777879) (lf 1117012562409242714) (lf 1777879) (lf 1777879)) (node (lf 17249018097) (lf 104465954111536) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537312389) (lf 981901273039798283) (lf 10537312389) (lf 10537312389)) (node (lf 21475369020) (lf 8486484153190006341676) (lf 21475369020) (lf 21475369020)) (node (lf 53332690051161) (lf 138004279803930) (lf 53332690051161) (lf 53332690051161)) (lf 3391803)) (node (node (lf 1302685) (lf 1080990363735162982) (lf 1302685) (lf 1302685)) (node (lf 14027366537) (lf 981890277923356730) (lf 14027366537) (lf 14027366537)) (node (lf 61030076604459) (lf 138004280164422) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 1409359877) (lf 105562176487464) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1026943870812586080) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 963886875604074580) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 127555698114586) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 105557411708939) (lf 1302663) (lf 1302663)) (node (lf 101167016476820) (lf 1026943867054456872) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955625000986) (lf 9150666049822886068324) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3482023) (lf 108864403341382) (lf 3482023) (lf 3482023))) (node (node (lf 10134659209) (lf 1008923973604081750) (lf 10134659209) (lf 10134659209)) (node (lf 6644359235) (lf 9150666019036560490540) (lf 6644359235) (lf 6644359235)) (node (lf 6778806339) (lf 1130525563401519142) (lf 6778806339) (lf 6778806339)) (lf 3227975)) (node (node (lf 1335331) (lf 123155772080168) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 1008923970718318650) (lf 120410416439491) (lf 120410416439491)) (node (lf 892973) (lf 1044926382142177288) (lf 892973) (lf 892973)) (lf 3375481))) (node (node (node (lf 73735) (lf 136348770959400) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 981879282806915112) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1044928583178731558) (lf 16577650871) (lf 16577650871))) (node (node (lf 1712273) (lf 7114014731) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925142) (lf 8043600165833586163756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 1130496974353940492) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 127557845844056) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 1035947770391609434) (lf 1269787) (lf 1269787)) (node (lf 15369543875) (lf 864791191127326774) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040484) (lf 104465416757296) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424597)) (node (node (lf 55528357437477) (lf 100066027585590) (lf 55528357437477) (lf 55528357437477)) (node (lf 6241689613) (lf 1117015860944044090) (lf 6241689613) (lf 6241689613)) (node (lf 131957436235982) (lf 828747003226963980) (lf 131957436235982) (lf 131957436235982)) (lf 3359103))) (node (node (node (lf 106507) (lf 94565113888779) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 123151745237032) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 891817190964641830) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414163272303001642) (lf 8265006130714777223212) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6376087631) (lf 138001461198870) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 1071984269159415896) (lf 3309863) (lf 3309863))) (node (node (lf 14832345229) (lf 1117015860944044043) (lf 14832345229) (lf 14832345229)) (node (lf 14430101703) (lf 981884781439172662) (lf 14430101703) (lf 14430101703)) (node (lf 9076843046387410583718) (lf 15570763893) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 88859811120682653817520134) (lf 131951865233466) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448523) (lf 8855392024062220468288) (lf 14027448523) (lf 14027448523)) (node (lf 132506789224625) (lf 936853185493598220) (lf 132506789224625) (lf 132506789224625)) (lf 10469457931)))) (node (node (node (node (lf 1204359) (lf 131951865233419) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1008923974744932438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 8486529200181396406336) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1071984264730230806) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 1008906381418037302) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 1117009263874179112) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 8855464099248444571744) (lf 16711885013) (lf 16711885013)) (node (lf 17248952513) (lf 999900284157935664) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 1026937269984591883) (lf 1237015) (lf 1237015)) (node (lf 12953575609) (lf 8486511174787770613804) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 138001461313572) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522875)) (node (node (lf 1843359) (lf 131950724382826) (lf 1843359) (lf 1843359)) (node (lf 15638143185) (lf 105560230330426) (lf 15638143185) (lf 15638143185)) (node (lf 13355929156955920744490) (lf 138004280197194) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 123154362794024) (lf 4630683653) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 1117015863360159840) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734814781461) (lf 981901274113589332) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 117656804573242) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 1035953265466703912) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1117024657037197418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 122058542874718) (lf 3211529) (lf 3211529))) (node (node (lf 1777815) (lf 1035945571368353878) (lf 1777815) (lf 1777815)) (node (lf 13624713411) (lf 981884780365168694) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 3422904355) (lf 819749700650844204) (lf 3422904355) (lf 3422904355)) (node (lf 119860593516682) (lf 1080981565829988410) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 1044931879700398088) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 1122439) (lf 94567328596012) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 94565113888808) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 8486484176279750525014) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 7969786164642314584102) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 131950724382778) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 9150404810258172526636) (lf 12953526455) (lf 12953526455)) (node (lf 14832853149) (lf 1130512367516958732) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 972886383914582086) (lf 3162391) (lf 3162391))) (node (node (lf 120407194837147) (lf 1117012563415990362) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369543813) (lf 8486457137089800208438) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 125905692565667) (lf 1008906382558887990) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285802430476) (lf 1117018059967332410) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1657386792662171728) (lf 828753600296828940) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3473791))) (node (node (node (lf 1155211) (lf 1116987274648551468) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 131948912001064) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 9150666042126304673878) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 1044953871946547238) (lf 2105595) (lf 2105595))) (node (node (lf 1243039678052057092) (lf 1035933476472012864) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1414162721943142426) (lf 8855301941074556616748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1130525562327777302) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)) (node (node (lf 6375596059) (lf 125351439925259) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 8486511180285328752694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 138001864179780) (lf 136904835916005) (lf 136904835916005)) (lf 3375461)) (node (node (lf 100066766635142) (lf 981890282352754752) (lf 100066766635142) (lf 100066766635142)) (node (lf 13893198023) (lf 8412679173491640680512) (lf 13893198023) (lf 13893198023)) (node (lf 8892402629997261095088) (lf 855780696156143636) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 105563586388032))))) (node (node (node (node (node (lf 548869) (lf 117658214260822) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 1080969474155085888) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8265123235300205346880) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 828753600967917590) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 864791193073483830) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 1008911876090232872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384981) (lf 8486529214475047567450) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 7231916403891613597738) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 1080969472745799744) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550622) (lf 954857686116761644) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708973774) (lf 138001058578458) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244337)) (node (node (lf 1826975) (lf 1117018060974129252) (lf 1826975) (lf 1826975)) (node (lf 14564335815) (lf 9150611981338590085174) (lf 14564335815) (lf 14564335815)) (node (lf 136905372803301) (lf 122058542325854) (lf 136905372803301) (lf 136905372803301)) (lf 3539301))) (node (node (node (lf 1597579) (lf 94560953106439) (lf 1597579) (lf 1597579)) (node (lf 11476942986) (lf 1117010365802020950) (lf 11476942986) (lf 11476942986)) (node (lf 102157552558725185994768402) (lf 8855473088855513284672) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859795) (lf 7674611231267590848538) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1080963975187660854) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 1117010363385823272) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 1080987063388291168) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 127556100948016) (lf 3219847) (lf 3219847))) (node (node (lf 12282224791) (lf 1080980467862077524) (lf 12282224791) (lf 12282224791)) (node (lf 1153027620231119024) (lf 8855464070661142249516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 1130496976098770982) (lf 15101305041) (lf 15101305041)) (lf 3473729)) (node (node (lf 12953297041) (lf 1117024658312331376) (lf 12953297041) (lf 12953297041)) (node (lf 1044953874094915720) (lf 1008922871206674490) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 893035) (lf 138004280361054) (lf 893035) (lf 893035)) (lf 3359091))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 1117019161895043174) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400518164) (lf 1008922871877861460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 1044931881579446308) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 123154362794042) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1117019159478976552) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 1130512367248523272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 999907981276201030) (lf 3195149) (lf 3195149))) (node (node (lf 12416360585) (lf 1117010364392734806) (lf 12416360585) (lf 12416360585)) (node (lf 15235375299) (lf 1080963973643714614) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426180) (lf 1130514568553513002) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490125)) (node (node (lf 11476983971) (lf 981879287236476972) (lf 11476983971) (lf 11476983971)) (node (lf 7315529803) (lf 119853881704506) (lf 7315529803) (lf 7315529803)) (node (lf 7449960551) (lf 127555697967112) (lf 7449960551) (lf 7449960551)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 954857688331354156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 100062672109608) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 1008923971389489238) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315186392) (lf 891813892429758502) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1035922479140782124) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130500273425743892) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 127557845893208) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 1035951066443415563) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12027736546106338197510) (lf 8412679167994082541622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 1130534360165761072) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 15369281669) (lf 116558702215226) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 136347495776314) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074449) (lf 1044928581433901068) (lf 132507192074449) (lf 132507192074449)) (lf 10469310475)))) (node (node (node (node (lf 548899) (lf 125354795368459) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 1008922875233304660) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583965201) (lf 8855419045659984740416) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 891813891356016662) (lf 974899) (lf 974899))) (node (node (lf 702640716170477700) (lf 963870384875814966) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132503030833297) (lf 1116998268757737512) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930391) (lf 8855473103149164445786) (lf 136904298930391) (lf 136904298930391)) (node (lf 25636552814) (lf 127555698245674) (lf 25636552814) (lf 25636552814))) (node (node (lf 1220741) (lf 1116998270033264704) (lf 1220741) (lf 1220741)) (node (lf 12819284126) (lf 8855401020266358947884) (lf 12819284126) (lf 12819284126)) (node (lf 1008928926440472734) (lf 1130514567479771162) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424567)) (node (node (lf 12819095703) (lf 126453166194790) (lf 12819095703) (lf 12819095703)) (node (lf 15637995657) (lf 9150666024534118629430) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 1130514570432561222) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 9060171816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 119857237278810) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 991349) (lf 8781415875692177211418) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 1116992771199516683) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 119853881704488) (lf 12416491669) (lf 12416491669)) (node (lf 51133398212635) (lf 9150621013826612281444) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 1044953872617635888) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570601027) (lf 9150620983040286703660) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 1130512369261789222) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 1843393) (lf 116558702215208) (lf 1843393) (lf 1843393)) (node (lf 6107553867) (lf 1080980466318344250) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 1044925282630533128) (lf 7584194605) (lf 7584194605)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 131950455947304) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 864785690750451752) (lf 130303739125901) (lf 130303739125901)) (node (lf 972894631594852500) (lf 8855464092651374805076) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 1071984265669754916) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 125353654517818) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 819749694074175532) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 1130488178260787212) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303))) (node (node (lf 1777849) (lf 1008926172627337306) (lf 1777849) (lf 1777849)) (node (lf 6778691653) (lf 8043645207327418089526) (lf 6778691653) (lf 6778691653)) (node (lf 128108474179749) (lf 1130534359763107882) (lf 128108474179749) (lf 128108474179749)) (lf 3342675)) (node (node (lf 15235113123) (lf 94568469839916) (lf 15235113123) (lf 15235113123)) (node (lf 7315529797) (lf 1035951066443415610) (lf 7315529797) (lf 7315529797)) (node (lf 16108085478) (lf 1071984263790706696) (lf 16108085478) (lf 16108085478)) (lf 3473789))) (node (node (node (lf 1122437) (lf 1026915279751708683) (lf 1122437) (lf 1122437)) (node (lf 1450033) (lf 116553870164008) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 1026938369899003990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058409375531192) (lf 999900283486847014) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161207443) (lf 981890277923356683) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 1130496975025029142) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 1071984267951456326) (lf 3178789) (lf 3178789))) (node (node (lf 14832345243) (lf 1080987064931844192) (lf 14832345243) (lf 14832345243)) (node (lf 13893165251) (lf 9150548930943806783542) (lf 13893165251) (lf 13893165251)) (node (lf 9076870068535266394310) (lf 138002266783818) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244383)) (node (node (lf 56628540153895) (lf 125354795368506) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 8412670166292385923136) (lf 6375989319) (lf 6375989319)) (node (lf 132507057856721) (lf 909828289194442764) (lf 132507057856721) (lf 132507057856721)) (lf 100066027552779)))) (node (node (node (node (lf 1204357) (lf 10469851147) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 1080980469271363668) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948497) (lf 1008911876761583680) (lf 16174948497) (lf 16174948497)) (node (lf 13651122103079349665842) (lf 8781541974282720559126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647185) (lf 981884783653765174) (lf 647185) (lf 647185)) (node (lf 131953275011216) (lf 1026937269984591912) (lf 131953275011216) (lf 131953275011216)) (node (lf 16711885015) (lf 9150666044325327929434) (lf 16711885015) (lf 16711885015)) (node (lf 17249018081) (lf 891813893100847152) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 117108525670533) (lf 117108525670533)) (node (lf 21475369008) (lf 8855419034664868462636) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 1130534358689366042) (lf 53332690018385) (lf 53332690018385)) (lf 3440955)) (node (node (lf 12953313437) (lf 1117019160485757030) (lf 12953313437) (lf 12953313437)) (node (lf 15638143173) (lf 1008911876090232890) (lf 15638143173) (lf 15638143173)) (node (lf 13355938164705535475786) (lf 1130534361642156102) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506539))) (node (node (node (lf 2483101701) (lf 105562444922920) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 1035951070067343456) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 991351) (lf 909831588668850202) (lf 991351) (lf 991351))) (node (node (lf 1695879) (lf 116557292929082) (lf 1695879) (lf 1695879)) (node (lf 11946721428) (lf 1035951066443415592) (lf 11946721428) (lf 11946721428)) (node (lf 12765570287955624935450) (lf 1080990361923174502) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3547567) (lf 111063426596938) (lf 3547567) (lf 3547567))) (node (node (lf 14563860629) (lf 1026938371845161046) (lf 14563860629) (lf 14563860629)) (node (lf 5570650179) (lf 864791188308705334) (lf 5570650179) (lf 5570650179)) (node (lf 7181492323) (lf 127554489851942) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 2617548835) (lf 125354795368488) (lf 2617548835) (lf 2617548835)) (node (lf 119860593516738) (lf 1026938369496236090) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175177957) (lf 8781397851398063046664) (lf 16175177957) (lf 16175177957)) (lf 3408249))) (node (node (node (lf 188423) (lf 819749693805658123) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 1008900880973791272) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1080980466318524500) (lf 52232775721031) (lf 52232775721031)) (node (lf 1117028512710705334) (lf 828759099599880230) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14027202705) (lf 9329000506) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 1130500272888872972) (lf 761941) (lf 761941)) (node (lf 3178773) (lf 1071975470918910040) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 119853881704459) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 9150449851752004452406) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 138001461411888) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473749)) (node (node (lf 55528088969221) (lf 864791194482769974) (lf 55528088969221) (lf 55528088969221)) (node (lf 12249124504285802479684) (lf 1035953265466703930) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040902862) (lf 855768600991186956) (lf 16040902862) (lf 16040902862)) (lf 3383707))) (node (node (node (lf 221195) (lf 94567328989228) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 125351036928040) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 9150621006130030886998) (lf 53332287348821) (lf 53332287348821)) (node (lf 892989) (lf 972881984257458214) (lf 892989) (lf 892989))) (node (node (lf 1220629) (lf 1008911878976176192) (lf 1220629) (lf 1220629)) (node (lf 1414163272303001626) (lf 8412580083304722071596) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376087583) (lf 1130512368188047382) (lf 6376087583) (lf 6376087583)) (node (lf 3457321) (lf 1071984269562069086) (lf 3457321) (lf 3457321))) (node (node (lf 990878240020267148) (lf 1117015862219309152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 8855419040162426601526) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 16846225592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 88859811120685952419553286) (lf 136349911810106) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 9150539929242110165056) (lf 14027448519) (lf 14027448519)) (node (lf 141303419117745) (lf 6493929535256949604372) (lf 141303419117745) (lf 141303419117745)) (lf 10470121530)))) (node (node (node (node (lf 1335431) (lf 131951865454704) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1026938373254447190) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 1026926275271098432) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 1026920777309929483) (lf 253959) (lf 253959)) (node (lf 3959873587) (lf 1008923970718318632) (lf 3959873587) (lf 3959873587)) (node (lf 1777877) (lf 9150612004428334268512) (lf 1777877) (lf 1777877)) (node (lf 17248821441) (lf 127555698294832) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575601) (lf 1008900881645305900) (lf 12953575601) (lf 12953575601)) (node (lf 15101321437) (lf 1130512369127571492) (lf 15101321437) (lf 15101321437)) (lf 3350935)) (node (node (lf 15101075615) (lf 136347495776267) (lf 15101075615) (lf 15101075615)) (node (lf 15638077577) (lf 1080969471201902650) (lf 15638077577) (lf 15638077577)) (node (lf 13355938164155175485482) (lf 1130534361910591562) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 123151745089547) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 1035953269090599012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 8855419056655101018196) (lf 48933972254741) (lf 48933972254741)) (node (lf 974951) (lf 1044926384021225508) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 117653516009483) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362289702) (lf 1080989262411497512) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120410684874907) (lf 16845881461) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 15570813112) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 117656804737110) (lf 12416376969) (lf 12416376969)) (node (lf 14161584323) (lf 1008906378532044854) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 11208532131) (lf 94568469446700) (lf 11208532131) (lf 11208532131)) (node (lf 119860392116362) (lf 1117010363385823290) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129856929895) (lf 104465953783816) (lf 62129856929895) (lf 62129856929895)) (lf 3506553))) (node (node (node (lf 1237127) (lf 864785695515344940) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1080958476085461032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 981902373625217110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 1044931881713664038) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 136348502523962) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 954857684640153644) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 999907981678854214) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 1117012562409111563) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 954863183674900534) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780423) (lf 1130517867491098672) (lf 65428391780423) (lf 65428391780423)) (lf 3277145)) (node (node (lf 15369281699) (lf 1026920781068402742) (lf 15369281699) (lf 15369281699)) (node (lf 1695823) (lf 126450951569466) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171696) (lf 7231871351402665394188) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3506559))) (node (node (node (lf 1269899) (lf 1116987273641295883) (lf 1269899) (lf 1269899)) (node (lf 62125695639569) (lf 136347495383080) (lf 62125695639569) (lf 62125695639569)) (node (lf 1549291054346977364) (lf 8412724223781565628506) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056429) (lf 8781623047872106397734) (lf 2056429) (lf 2056429))) (node (node (lf 151738241949700) (lf 1035933474257109003) (lf 151738241949700) (lf 151738241949700)) (node (lf 4362575931) (lf 9150449846254446313516) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195735) (lf 138004279771158) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 6375596055) (lf 125353654567012) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 1008906379203444790) (lf 14027382981) (lf 14027382981)) (node (lf 15638257893) (lf 138001998397510) (lf 15638257893) (lf 15638257893)) (lf 3391845)) (node (node (lf 126455045701766) (lf 1008911880117026880) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972619) (lf 8486466149786613104704) (lf 14966972619) (lf 14966972619)) (node (lf 9445818464107209818288) (lf 7305703368091958116372) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 116558702215175))))))
set_option maxRecDepth 524288 in
private def p30182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3436786a70d561ba437981f300160562665cccb0de5407602c9010a01b100c8064cc99a62332480880c51e91406e0258090a03317045ef500f87ea403a67bc3ed07e2363a357c6f10dea1a9435786bb0e7233da80bc6ab202b1b3c0535001a002099c33890031a0635146a48cc107e2176c6478be102ae029c36586cf0d4a1aac35d873519ef33dc0355013849a088a65bc07904ce19c480983e70bb632dc6478be1042a0a1438286a50d961bc4053901102ae3402809c6711a66364480883f10dea1abc39c836706d60cc422a8d9907fe1442808c1bb03e5403e03e8671077940363389006a01700a4113500980b207c47d881b5044e34fa18ec2bb063a0c22803c4670a210c7618e8d529ff719c41f683f11aba3d346ad4ff38b2a0cc425883b29f5f01fc7d74cd9965a171c598400980f208bc0608008998f3d346c941b1998e3f547dc8fc303623502384c0d901be3f0468141b19fda35ec6638fc31faa0614185830f05760b3c0d88cd8850f1c2405341b199e601847f9817b01be015c060822f062209ac03c8ffb036202ec1ef80a70d961b3c35286ab0e0a1b8414381230bb635c41fc83f71ae611746b641b18cfe19f433880af01aa06c42ff8d710a1a176c6b98b1709d62c827fdc08310ee16546b74ff38c4a341c7e5816b05653fb67e18d52998f01847f681bf1fe606146634fdd8f661b82613cc2b0b8e309a666c6e119971ecc3674cc7819a3fb40df807d1fd601846bd830b061e02ec18882bb059e3f7c7fd8229200607fc8038d071aa635dc13383df0ad63f74679805701be331c06280a71ada1b2c36786a50d561c1437082870246176c22e8d7107f235ca663c05707be19c43118619198e330466583f507f23cbc6648473199a165422e8c5e9997099c8008ccb014e176c384c6d3050e1abc384500799e605ec6834ceba00a344c0bf8ceaa00b05ec0be8cfc99ef001c1b3400984ce19c41418fad0e0a002402b805b0d4a33bc67b86fb1e9a08742ca8cf8a00701dc03c8d02a00303240628cca9ff718947fd82b29fff34140bd8cf09ffb340c0bd8cee9ff701f40b98fa69fe31f0c36e4fed9fda01843128ff103f93fe60338ff7814e3ea67d486ba9feb11740914ff3858a07f27f6c6251fda3fc616282b09fdf29742e38a5a9fdb006433f807d1fd6096c7ce80909fd7071c1134fe98aba0db27f3c31b058a0c227f2c2bb06223f6a7f1c26500b2029c7d686cf06221aac18486f3057607c27dfcfbf0de13f860bd811e9fbf05b47e54fdd8c4a05041594fdb85063d1c0f84fd98f861bc27ebc7c50dd13f5633f825d04c23f4e04081c1044d3f463e187309f9f1f143664fcd830a0c7c1854fcb8ce23f2603f81649f43189430c805f00c20b5c7d04fc7815a0a4a7e2c6a50d76019a7e1c185063a0c2a7e0c18b1f2d3efe3e186ba9f7b1f1436c4d7b9f7a0ba46bd4fbd86120b7c6bd4fbb8fae1e9a7dcc08104453ede3e587909f6b1bd405386af0da53ebe3388fae858f0b1c18e83088db71b2435586db01f13ece03f8fae813f028404f8fb1837607c27d7c0eb02d13eb61418fab814e1c147d4c7c30d953e9e023808c9f4b19c41f783eb1f47365c7a68d9e9f4302d41874f9f892211b27cec0ad061d3e6e03081bf03f93e6603081bf03fd1e8e3ee85df0d6b1ad43d14f118c6e1a3c7888ef89f2f19c4789c07f02d11c4631b8f128d6f1adc3884f958392072c3164f938b0a199a7c8c72106293e3e09582d69f1b18dc3484f619ec21c4a359c7b90d661c941894f8b85460aca7c4c64f05c219aa7c3c64f0d320b943354f5f8d2a3d7a7c2c12b08dd1ae635c87209f07070402481e8891310a42448f709f03190c3484f7f88523dca7bec31505823dee390870b8fae1c2a7bcc19306193dde17682b29eeb10a42458f7389c63dc6086844c9edf0ba47b6c11305653dae32684970d323da6175866a8f571eac30b47558f761d527b3c04d03d13d963b4877b0e351d863eb87609ec71d847b0c7d70f693d7e2c086669ebb034c1494f5b8b1a199a7acc6b30e1e0b027abc29101753d5677c85191ea71ee43dd87769ea3154c343844a9e9f190c15f4f4d81060ff41a183c09e971a5c3374f49850a3d1e37887c30e090006003800300020f8c22d836502423d1639b86e38f361b8a7a1c0b3016e00ba7a0c6310a9a071633d87810f761f320e1c1c3038a18b279fc64d0a0d3cf62fc840701753cee1fc81870a113ce634c866e9e6f192c3364f2f89563cb47974f35815602d40d94f338e623cc63e1874888e318642368bba88d711c430e846a8a5714ac29386889e5f33242588ccc8a170dfc23543b981060cf41dc45078a1602e42834f2d830e148c795c3f90a190ee61fa83b89e5319ec18987c90f961c8a793c1e703be00ba792c4d10762169c259867b0ec23c8e3eb87c69e4318bc32e85491e3f1edc3bfc7cb0efd3c7611f8f1b8cf61c0c3d287ce85ab18ac30e818903160b5278cc4d1076212e278bc4cd09693c5631786370af216f4789c65d0d1e3c463da8f0f8fae1f52786c69705ce3c2e253866a9e13189c30e81fd0ae930de61b8c4908f231a261bc47b08fa30da783c62f0c7a197a782ca0705fe27d2781ca0706062742780c42d085e00ba77fc29f05fe0bd277ec4cd09d2108c25943d78b5a13541eb4efb83de083a77cc62f0cb5) (ReplayFast.packedGroup 6 0x1dc82c817900aa19c413683f3011a355c61281f30dea1dcc3698739014e428405f8d8119b612c48428c0d213f16546a14c258ce215846bf81979e9a36042588a84811b09b402a80c5014e1b2c36787c30f661c14379828903e617642df855d184900260c08d0900ee41640bc80ad016201540cb83231aae0314132909d1b1a0fcc7d682290446350c004822b19b6023468e509d84ca02e42eb85d30aba17640f990879e8e0a22376c11d0302061c376902b1a111bb603b83111fee047484b86ed04160824815907782f202b402a90591aae34746c582930536092483b85e9210e08a46a18cdb1b1a09a405f83f31f9d1bb608e90971fee02e405886712132427482c80df00ee05e405c80550ce21bb46c180c707ca029c36686cf0f8a1ecc37486f303e615742eb8d8d0ac235fc7a68d8109620562376d05901be015484f81f30dea1dcc39c90a11b0212c437650a1817202c43388f4d078235fc194845d07de0db284fc0b90aba175c6c685611b160e246bf46ed80ee05e437681588f531f2c3d48616a13b0994134826d1aae350c6c68227210a174c0168cdb0bda0f046c1909b8792360284cc11d2055425e8158d88a12b17d414d4ff7823a40ac696406d9fee01b282cc0b1036a06ec82c5093810e334a848c033010d423e1318d56a11b02e41f483ed1b2636a481cc56d0bad3fa63389038840b02e405a80b10ce236047a683c11afe00b4194845d1fd20812845c55d03fd422605c85690bad3e961f98fa4a10f09246a180b9015a02c4338829b0bd236342ca83bd1b01346e68d8fd31a7d09260e082488e771c7c39d508580fa092c1114f31814e104479886caa10702047f5424981020924112508180aa02fc04380690d9340f4364507f81be047a83ec18b061541d603c821aa0d711c4107c20f0dee1ef2238c62f20d5059683a807f08e219c4312818102ca05ac16f82b2a0f70bfc18950798fb21c563e58714a0ef033c1288292a0eb11c416f8d06a0e73f346825071a0c61c92837c1d3056d3ea632e8f9f8cf61edc3e587c88def1e9437b47b9814e3ea403447138bda174a32fc37908e511c638986710cbe2f1c3118fc320c232fc08e82ed17ce41ac3da87d70faa3e3427384f309d62eec238849117a1197e32f8f9f0f722d52835c6370cb93e7e32f87b9061235ac830811d197e190c1768c2d1f3e139c7c6906b0fa93e7e3388c0d0c32188c6c484f309d630047cf8c16a0971894825504585d20ac25c6c7d90ec71f2c3b147b985d21c4e31290451ad5197e18882ff0612418465f811d1ad6197c14f82f70e261c743eb872d0f6a1f843dc82ed171941a613e8312971b3e043388c950c32188c27384f309d631ec7cf8ca88f7318f432e465f8ce22dd4188830920c2047465f82ff0c32188c8348b8d0c6e0c54392872b0f761cb43dc87e10cbe3e3423a84e709e611b45b5506d9fba1bfa835c7d70f6a1972834c31120cf0c241768d6a9f23336438987d71f2141960c2830aa0c71eec3dc50619a123ebc67a505f81ee0aca679ccf320bb3ebc683475b8eb61dec3ef47538f961d4a82dc10b0565411615990451a0d41661138d42a0af0c6c68346b986261ae438950558bb2173a829c64109da1a42828cd8107da3632827c18b061d41360da82249fdf06047ef4faf83123eba797c07f0ce200cc01a8cdb19d203940b8816699b30a7c17b482b87f6179c2e948278fae1f547c646d98db21f1435e42879f7209bc33886250c42186433e867f1f860a1c6bd81b104ce33645268a5514ba20ac4138fef0b8217242b8857914be3d342ff839f1e5e3f04825d04505653cbe0ab8285018a3cba7e0cd030b2a343a66cc26f050e06c46bd8fc31a56082c6618d7704de188430c867d0cfe0e7c2ff8d71071e176c2bc8cd8850f3f0c3128619030a0c3c14382d71f8234ac105813919853f067dc81850c3218941878fc3050e0b5c7d790031fea0c2c1888fa10ce2293452a882d104e3f0405d81a713513f061ef840107f6101c27b8fad019236846cc84b11a2113de0ab84f71a250a1e0c2830f1f863e847dc82cf2096173c2eb81ff0bb20f7c1fd840700523f048018ceb061e0b3c185831119e6015c6a08d7104c60324143504b8ad235da824c6710cfa19fc79684070c06174a823c3fb01753fd613182651a4d1c2602b8d4b1a8a1c240bf8ff4a0730fbc1f59038a08b03947e04fa7815a02c47d34fe38b9e175c2ec83df050d3d26132805903763f8c1ef85d70ba615742ec8f4920213f3e10e80a71f9e1bf2355c6711a8e3d346a246a580b2099c05386cf0d561bcc36586a50e0a40447d882bb06120c442e18288a08702041118227045206d47f15041837615840fc4ccb99963ec281fc7b30de540f63d986bea05b0164105902ca07719c41f683f1207334c47a68d2ea06f015c0538ccd024540d63eb8712a06702e418750318ce2309e04183bc984b30942e18c26a05f116462f502d806a019a815c6250c3206147e182d7061d3eae69885611b1d1b1e3e286c6850b3eac142502985763ec2813c6711a02343c2b08f4d1a193c8e30b867b1e461e9a37dc6cb0df6029c0ab8220a04b1a44811c67b1e461f52810cf0f0ef9407e6c8900d1b413eee2a486171f761df2046c049011933060c7900d1a9612c40be807b00b21a9c05380c502723302353c07b00b2)) (q (ReplayFast.packedGroup 6 0x430669081971e8a09ac3388cfd1e9a3e940be807700aa029c36787b321ae436c86050dd9f8634aa86dc735219543661fa83bca1833d146bf8d2f2182356a86bc1971f4a01dc0be8d211e8a09ac02a80a70d9e1ecc39a8cfd0ce23d3400490cb21ab35fc18590d3863635b2868c009219334b4864830aa19f0aec18750cd810619c41fa80d7215342a41e050cb80aa020c33884f306ca0ca41df4d21832e34848418d43202f3f340d84d21a02e348467e50c9863634aa690c6710106348280bc67119fa3d340cb8fa502fa01dc02a8d4f1a4e350c1368205202e431e3708009061e0aec3848cef058e3502862ccd7201e357a102c083001202f406280bf018e0814113801f01760fd46af908519c13486113802d077d33f60cb84b11b3e34846a3826b1f4a05f403b805519fa029c0628d5d21873f346c04cfd832e12c46cf8d211a8e09ac0be800900aa1b3c3d986e10de63604187830b05763ed467e8d309a43065c2588d9f1f4a05f403b8d21018a02fc6ae908519bd430610586a49a4301540408d209f6b01547d8820b1ade0c6c6ae4d219fd6089c69881c104da34840538209006e3ed285fc40120613d1e10582891e8e3ec285ec3e100aa0cc41b350bb80aa0d9a84bd097200942e67d886f10d5e42c63e1855d0e0a42c42e7507f863635ca67ec2cf20fe33f280dc2292035335e06280bf19ad42de1058c249b1b0204113801f0cfe02041118227017607046c64197832e36247e18d72a163176414450a9804202ea0cbc671032e12c46c08fc31add425e1638d72a05f309c6c04d9587f6188430c882b061e175c16785749b1b03441304ccf8102089c016867108020f021f9c3fb0c4218640408feb0ba6175c2f38574832f020c20083bc801302e40c08197018a02fc06380091a0a333c688900f0e2642c2004c185030e362484b80b90012065c06280c707e6422c6ca9031030e06140c186710c32188c67a8d8d1b021654854846d205e3612854c185032e031c1f98d83070e35fa84bc009030a4262845c5d32072356c2f68d9087e7061c0c28183032e031c05f800921060fcc6ca8d432113188c30c836308e619c46c48cf51b1a360c66d845d201e422c62f4d95830e06140cb80c7017e15aa671cce3201e36822b5cd891b06336c2589096840b352c66a8d490962403c6a341978012060405c8671032e08146868f4d207242c2102cd95040a064c05c86710ad64224828cf4d20a142268188cf68ad715ac6ca80b90012065c1028193214242a40c09083200605e402a8671014e1b2c36687c30f8a1aec39e8d8d1afe3d346c090bb215d15ae6ca80b90012065c102819321420644841908d0ad5081600490832112365405c8197214235ec135820521573f9c6a050899b2a00241028197211242a40c09083200605e402a80a721563f9c6bd90b9216e19c47a681810012420c801817900aa029c36687c50e7a1b2c3e186bb215242f48578d6ea17b015485dc00700d142e60cb8d6ca16f00248418d40a1571b343e2873d0dd2400c0bc867102b200346a18d7f1b1a3d348578d80a153065c0c2818719fd33f667e84b119f1428684c826b1afe40e46c6508d8d560fb46a7456b83020024841900302f2015405386cf0f661b840cb80b51a8a33bc83f82bb040615ac6a65089817219c48448fa51b26423485050898ba640e42f68d9307ca36427d1c6711f4536560cb80090172422481c8d9499ff19c46bf8d891e9a12c46c0419783020024841900302f2015467f90ab032e345c68190b704d6029a845c5951b01065e0cb8cff06c6002484186710c32188c0c281872152350c6c6908b19ea11cc22e8d810b2a12c462f4ff39a8609ac6c64197a15633fc0c080092106400c0bc8055023a063c0cb8d431b1a09ac05386cd0f8a1cf48458ff31b01422e0c080092106400c855817900aa33fc6c68d4304d6029c05c80b5016219c484550b7a15633fc00480b9016a02c433890b12117422c1e050b580aa0482859c45d19f142c6004908303023f060b28fc11a2d42be2ca83b2a1171b3c3d98735065200b402a908b06cd42b615d81fca15733fc1f88f459af6363267fc205017202c433885d30bda33fc1f483e3077a366267fc2050012060467f8d091fce341a67fc0b90bae1574004908902f2362c0c7819319fe3d146d350a9830e06146c450a79fce35ca7a2c0df1e89429681e874a9e8b015422e81211e8a0daa851d0311b1d081610283f3801242240c28d8a840b06040049083200605e402a81b1210e061c6848d8d1b12060c1f98cf5014e037c36682050f8a12c4374815887e70fb433883f307e2061c66350a19e9a366a102c1791fee029c36787b30e6a19c46c082051e9a0aec6bf909d88ba40da67bccf71b2e0fa46cf4197832e362284cd0831a85425e8078d80a10f423c6a15077a006340c0dd8c24a0b335942b38d5a9fef19c41f583ef1b023d346bf4fc59b1a09b46964cc7998e366a7dacfc50d951bb62ca86ec8013060c0044c259f6a07ca004c009205633d2376c3b303ef00340ac4197832233d2046d08703ed00267fb811d0302061c84b90991a1201dc004820b041235ac6ab832320ed00260c090991a123fdc82c811d030e425c37680551ad600240468d8d032e355c062909c832f02e42e985d70ce2188430c85e9032e15d2046c1811a12) (ReplayFast.packedGroup 6 0x55c796861906c618842bc867d0cfe34cc2ff85611b511b5633886d4876f0d8c10f83b68dab3cb46c143b78c4218642e985d70b0615d2110c2490ce2065c004821f0a1a144c288845500ee01541f18221210635bc7a281b11a86355c13585db08221d2c3a687b30e3e1cd436a836b014e055c691422187c6092433881970012087c28685130a22115403b80551ae23d146a086fb02ae029c11083b68df718641b186210af23e9437d4d7180aa35ba124c197049233922e2c2cf061d092610f90312186015410f81970ce2002428884550a1a144c1248d6f1e8a0f8c03b833106ca1cc439a87c30f661d24367841107621714053815711ae034c6cd4d6f87c6174c2eb85d90d8b15743624249832e0924672c6711e5a3f346c1455f87e20d8c33880090a22115402a855f06520cc465b8fab06d532de3388ac381060f023eacfa10175157e1f886710012144422a805506c909261b1821f0dde3d1412485611f9a34b2124c055043e065c33880090a221154286851306c61bbc7a28249076e0fc430c86210af201dc2af86fb87e24064362c36b1e6610421dbc3f106c619c436787b30e6a0d941b58329076e3eaa124c363043e1bbc7a283f10c3218842bc8671032e002428685130a22115403b805506620d9439887350f861ecc3a486cf082209242afc157014e09b486842498bb2170c6d4421f832e188430c867d0cfe0fe420184071e8a087c6bf8da30492356c2ff81b10bb634bc2bc820b095f2b142e38ac8849300240cb840321aa087e0cb84071e8a100c1fc86210c3219f433f821f1b0609246af85ff036234cc2bc856104162b0c2e08ac4849300240cb83f9043e360c185831b1ae1087e0cb84071e8a0ffc1fc83df09ce01dc02a867d0cfe0924135821f0bfe1b140d88d81197e355c25785950bb62f940ab82f1014e1b3c3d98735217a0f1c2af90248d8b065c20383f90cfa19fc10f85ff1e8a092413583ff08060f7c03b815500aa188430c85790cb6165411080a702ae36a42e18be48cb7002402a8d5d1a623eac1058cb684431b3c3d987350d961f0c3a480550ce20cc485e83650ac2115469485070bb6339210fc19707fe400410f8d811fce35ba10fc6c52002065c2038f45049209ac20183f907be02bc05b84e700ee015433e867f0662165410f8bdf0abe170c5f285f90b1216345ec81ff17ce18c40da8f8d04421bec3ea86ff0f861f5c3d987490f6a1cd4208865b08f60d9210fc6210c3215742b790bd0b061ccc14b87c504521bf410f46c5832e0ffc86183df00ee065c2038f45049209ac02a8157014e1b3c3d987350d961f0c3a4867106621b12800c19704920ffc004900120263604185831b1add404e0cb84070c32100c31085791e8a00242ca8bdf0ac24322800c197080e3d14124826b07fe0f7c03b800900aa055c05386cf0f661cd437990d10376158485e81f9219e3602124c197080e092480090830362350a800c197080e0fe433e867f049217fc7a283ff08060f7c05981550c4218642bc8cd3044608a41b681571b523e962b08d231a5136a680c8be086db350403b805506da3574698820b0bb60a126a0c26704da34a2669c05500ca34fc693820b0ac24002124c249210642ac6a14249832e101c7a283ff080602cc00486210c3215e41248cd3079235048428fcd1a8535067e68cda99a7351c7d58d8104464064185828d17c1092600481571b520f2412490851a860c2c18d8d408493065c2038f4507be33541248cd29b53065c2038f4507fe0f7c6a38d31049309b41244da387f2100c6c84d9b80c202ea692c6711e5a357a377c6210c321bba690c67d0cfe102c1f38fa319a333442e94d1fa03e33ea67fc0550aba3094105905899fb174c2f685e91b453396289841099a3175c2b486028f231e443e587d90d191bbe2e985d70bd215d21dec0830ce20ffc1de46c5a17a0d9422a85070a26170c208436d80ee0154053836d1a52076604086cb0f861bbc1118227045206d40e08d19006e08340ec436d8662020402a80a70d9e1ecc39a80090ce2158485e836d08aa14441fc82271abe06d485b4249810201dc02a80a7032e002412490850446089c114801f036a3344362840319bb034c05d46c58d961f0c36280771a3e337401b808699a301dc02a80a70d961f0c3628cd1006e424c671c0550ac208246124cd18d961f0c3628077212233422b5c08100aa01ac019803719ca404c69244f789ee363c6a283e107e6364227bc36307d20f8c6a383f31b31081633e867f0ba6175c2b38d8d0c05065e33881970ad613dc7a68d93040a338c6c490971b5233fc13583f100ee01540dd8cfd0ac234846124ce3817e031c6714d238cfa19fc20585db0bfe171c5f24205832e15ac6d48d4b040a0a0c6c44205840a13da690c20b1ac513de2b584f7018a358c7e68d8889ef065c2b58da91b360fb46c482831a96165427b8cff9a6a429c0d844f7832e15ac6d482831a9601dc0aa8cfd1ac6082c35284f714f533f6004907f06150a0e004805501023fac7dc8d35044e0c3c185822904da06d40e082bb0622348c10481f10de21f0c38282831f9a358a2b5c197218233f405f80c7202e15aa67ecd21032e33f48608f4504d63e940be807700aa029c36787b30e6a435c0d890cb19fd4316057829aa18333f486080c5017e031c2b58fcd2189))) (q (q (ReplayFast.packedGroup 6 0x65c03b80550abe089c11181b5038208a43a686a304ca34c468c8037041a01ac35d86bf0f861ecc3988707217a0a2c2ae90548d47065c03b80551a52357468d8331006e082403586bb0f861cc435183650022117422b80dd19e2358409b8ce68e9b02cc004830b0622157c11182290802015405386cf0f661cd437985c91fc63eb42ae820b217a34c22e4c009061e0aec0598d291a360824804455f80aa34fc69382650416029c35290b10d95087e059819700ee015410f8d43044e07046968d571a3a099410580371ff1087e20080af0166065c03b8055211e029c194855d0b9e17646968d811aae0f241e1820b050a336c80d8d7c832f01b4004867104de065c030821f07be157c4a8908b1e8a0fb43a680d7017617244ac49518abe0f7c1b183e90e9a43343898cf68e9b40c46cc455f87be0f8c1f383e11f4640e4851421f843e157c7e68ce50df5157e7e6855f043e065c030826f00da00243a5908b0a43360c7a280d7219a14823a5cd8307ee35fa345c3fb080a36422afcfcd043e065c841806d00ee002402a855f19fa1a2a388c40707f636822afc21f032e420c0368077001201542af868b9fe6029c36687c50e7a350c6c18f45219a0f146c0455f87f6360a10fcfcd043e065c030800901a602ec03e80832136336a10fcfcd043d0f1e2028d6c878b0cc4857433986ca0034198812319f10cde64184ed18bd0b263388bc109da2eca10fc2c9043e1bec2018d7e843f0b240cb9083043e3fcc036807700aa19c405386cd0f8a1cf465f8d431afe3d147a684031b0236242ca855f178e0cdc19c82f305e21a2c1e283c71e450b2610f819700da01dc00480550e2205ec37d8f4519ea0ffc6c083310abe1cfc3d9873505911c460cb9083043e3fcc036807700aa029c38886cd0f8a1cf46c48f4507fe3604198855e8e23087c0cb806d00ee002402a80a70d9e1ecc39a8f450e220b261648d6a8e23139c1b186710c32188c2398cf508ba317c2e3836a8593018416481fd040600a42ae813108aa0daa37dc17d1b11087e6b580af0646087c14d43298d9e1ecc39a90bd1b010a0e317871084930a0c6a541979f9a065c6c180d700da002433882490e263d141948d7f00c63d34290cd81017619c4040909f12b10ca67a28d2d0ce2188430c83630ac215e44a88955017509260cb8d831a5a01b433886210c320fdc1fd8d7f0af23d142b08c8d0b82323c2fa8d8a83ef19c41ef8c2719ed065e0cb83df07c60f9c1f082491f45065e696819700da01dc00480550ce20ca4288850d049211542898fc51e8a148433886210c320d8c0fb85610af21cc464687c30b821bea194c06d00ee100c20383ff1afe3d146c08561066242f42af87330f8a1cf2110c081017507de02a8220832f01b403b80550ce2065c0fb86ef1b1235fc0be8f4d1b021d2c7e28f45014e1b343e2873d0652157a3a5c21f0ba51bbe33883e507c2331a352c055014e1b2c3e186bb00d60014612428f851e02ea0fbc19700da01dc02a867107be36246bf817d1e9a10146c08fc51e8a029c36687c50dd21cf40fb855e8acf0f2466d455fa15e350c1e4908519b50ca63388f4d1b020cb46be83831b15065e036807700aa19c4310861906c60f8c0cb86ef1f8a15e46c48d2d1e8a05f42b080a7191a1b2c36785c10f861ecc3a48735082213b4110c36306ca0dac1948331196e3eac6cf419787c60d8c036807700aa19c431086191b1234b40be81971e8a3f142bc8561014e323436586cf0b821f0c3d987490e6a1044276836a832f0f8c03b8055080236040cb90bd0aba173c10fc5e91b15065e39a87b30d9e029c1e4826902af336c8428d42800f0154003406d832e01b406280c70daa3f34692406d832e087c110806d02ae06c42eb8569209101b60368ce5032d088603682210ce2065c273855f0ace1d2c7968077001219c46998d5f1b22347c1058f4d02f636641f686a5208635223a5c5670ce2065c004821f0a22189430c830b061e0c6c7c745678abe16f411086711afe41442b3455f80da08840cb821f1e8a33940ab831d1a66357c132808c863b19c47964157832e1b54036c221043e01b40ab8f4507ce0c740d88d5704ce157a18ecfcd043e088403681571e8a0f9c850855e82af102c004867d0cfe40e42e985d71afe15a418590d30c0501b620582210ce2065c004821f0a1a144c28884550cfa19fc0368f4507ce159c7e685ff1a8212bc806831d0bb61d2c0bd815719da082c53e474b8bb60f9c03b80551e611bee3a48410863b01dc0aa8fff19e2037c18e9036895f102c33e867f0bfe188430c8d2f1ab615e410585db095d159e7e2855f8442065c3388009043e144422a807700aa14866bf900d19ea037c0bd83b7814e3334090406d8816088410f867d0cfe092403685d30bae180c2b3905904ca34ba036c21f0492102c1108671011a35fc0368f4d07c23602046c00900aa19f433f830b061e174c2eb831105761764301855d0ace4164697820b011901b61108197001201dc02a8d2d1afe355c105900d19ea05ec03642498ba617a47e68d8a8443065c10f824904420edc29081b10da9001e034800706c914861b18671032e002428685110c3219f433f86230ba6175c2b486030a4211bc6ca8d8a876f0884124821f032e01dc02a8671076e3d141f8855f1a821cd43d986cf014e) (ReplayFast.packedGroup 6 0x2418782bb06160c4402a8d4901023fac7dc82271a6608a40da820b04ca3f6a111c003032e01b403b80550ce20b241119083210e029c36687c50dd21cf416382f3065a3d146bf8f4d0dda3602196c2f3058e000c164807700aa065c1119083210e029c36687c50e7a01b43388d831e8a0f146c0832981064362179d09904450b1e00182231b060fec2eb85691b15088e1638003059201dc02a82231f8a029c36587c30d7602346c18d7f1a5a082c178c37f1afa00e403542c780060b2403b805504463f1405386cf0f661bcc04682c71a5a3d14105856120210b1e30c82230c420d8c2bc8fc500060b24046806d00ee01543388d2d1a863d1410580810ac2323461281b50b82089411482848447000c164819700ee088c34582f1211e087c69681bb19fe0b1a178c0030592088c3458197001235fc1028d4285931b5437d42238446087c0cb908f011a01dc02a80a71a5a1b3c3d986f307f6015410590110aba0b1e2e685e71b15088e1b1821f07e6350a10fc0031b0502360cb8fed042d002e0d88d291ace19c431086190cfe0d8c2b08579191a2f1455682091a36084c2ca82151aba2c54807825c8007065c338840b00060f7c05283e307ce0f847d18d21011a002c0adcf4d1b01002e1f183e10dde0ef46c740038816065c03686710cfa19fc00585ff02b606c46bd80030bb62ac40f8c20b21b9000e00181970016056c0d88d7b095e0db403b81550012015469481f1014e05f47ff900d1ac507c600480550d9a1b3c3e287b30e7a1bcc10f8d3f0102089c1878d1b036a0aec10481f0843f19c47a68d5d00da01dc857832d1ab20e0c6b2415b8816065c33e867f001617fc001806d042e0bc411182170816065c33e867f001617fc001806d001219c410f815b02f60b2437d415b80163f1410b840b032e19f433f85ff000601b403b80551e8a34b40ad85db058e082c040855d050a3094114904c8447085c20581970cfa19fc00585ff000601b411182f1a106056e3388f451afe350c2ed8f4d02b5088e10b840b032e19f433f800b0bfe000c036821f08061bec338806d0006002c20581970cfa19fc2ff8217043e3d347e280b300ee01547a28d2d1b02176c1058c93050a165411482231a85087e31086191b2e15e4163400b8006102c0cb800900160c3c10f821b058a0f1a10fc197043e0024178808d1fea09941028d2e85e3002418782bb00ee015420384051a5e364c105826502fa410c0538ccb1a89087e0048d5b080a081481c808d076634fa005c0030816065c10f800b0435087e00180090ce2002c10f817b0df635fc164d00719e9087e00182170016065c03b80091afe34b410282651a8606ec67f85d6801710146bf40038816065c03686710c42186433e867f06c6087c2ff8003036235ec2bc82c70abe34a42b085c11919000e20581970cfa19fc10f85ff001601b400480550ce2355c00186fb1e8a144428685db058e115428986c48007087c16490831fe601b40cb840b0cfa19fc2ff80031aad0b2620581970cfa19fc10f85ff06c601b431086190af23d146ab82c78bb6157a10fc00b0816065c33e867f0ba6175c2c18602843719f433f8cd0842f065c6ab400b8816065c03686710cfa19fc10f9083042e06c42ff8d5700161bec7a28d4307fe176c0adcd810b2a324a005c06d032e087c84182170362102c33e867f0bfe355c7f9800380ee015433880a70d961b3436787c30f8a1ecc35d87490dd21bf439a8d4300060bcc1788f45197e176c64984110b2616442e384d521760dac32083331e45000e036807700aa19c40ad8bc90006002c03582770435085e10f8009080e085c37d85c52009085e2008407043e420c1b1819700da002402a86710c32188c163830b061e0c4415d82c5059e11cc19482c904c6102462f821717650b260cb807700aa029c36787b30e6a1b8419c84091ae60b2485944099ac61174678432986c6352c6a38cef06621c2422e86e50e760d92163c401080e065c03b8055058e423c05386cb06521f0c2ae87490b9e17642088d890d9e1ecc39a80551b020cc42768364858f426410fc3630816065c03681550ce2188430c867d0cfe087c2ff857906da0b1c0be8f450abe176c6ab8d291ac610242b083ff191a165432d455f8ce2324c2e38c8e881301546948d1b0b92158410486ae858f065c10f836d00ee002402a80a7058e1b3c3d986f308120c3c6bd82bb20824372204c197043e0db46ab8d2d00ee082c35285611e890db67e28d411af50b1e0cb80b302aa102c10f855f0446089c114802d06c601dc02a80a70d961f0c35d82c70d4610241b68d3d041615aa351c671077d157e1b186190c4215e433e867f0bfe334c6a742c79a52346c6b381b719c5087e0cb800900aa101c10f80a102fa1bec69a8d6306160c3c105831105760a2c85c8d4a851702cc1138223036a08a47ed421f880e065c03b800900aa087c18782bb051634d46b1820b04ca029c665874c8517065c1458213058e3fd41d9c2691a510b1e1458009043e0c3c15d830b062210040cb807700aa029c36787b30e6a1bcc16382c91f6a34c2164c07700aa029c36787b30e6a1b343e2873d0d961f0c3a4806d066242f41d983650aba11542e78fe30bb20854208851305910b1e02a8d5d06620d946a9845d058e33c2145c009043e0c2c18884010166)) (q (ReplayFast.packedGroup 6 0x3cea08fc06306f9029e286850f0862131a050cfcd000501ae3e186e6800735ac001806a813f000c661408d837e07a2036c37908dd01ae0a58cc480cb100c2bc401d8da2029a004ccc5000700747e680090006047c00e4009803a000c004830f058a412c00e800300120c3c167908300ca19c467581571f9a07c2001c01d032e01ac041806d00ca0254050801d000600243388d011a0a0234681830b061e089c18882bb005a0a2c1e0408d80da000c6828d01041619c40358f4d1a1a0eb403280a3012a028400e8055011a35ec81386af20210236032809501420074004840106160c3c2e983110576176410b406b82ca01b4032809501420074001800900aa3404682820b00d602047dc822704520c2c18781b51fc901ae10580031a1e019404a80a1003a00240ab8d0306160c3c18882bb042e027c2ec86f50ba6173c3b983fb080a157439c8d11217a3432032c01d00ca02340358205023f42fc0d8408d811a0072035c16500ca01b43388f4d003a000c02a86210c3234046868d05041609940358d7b0af20fc42b09077108e410a032c01d00ca02360ec8fcd0119019600e815b00120c2c8418065023e068c7e5411f803a000c681826320e5019600e815b00120c2c03080550ce207dc03f8fcb02d203640d380bb07be047c053807900f6019208fc01d00120c3c15d80550d9e1ecc370811f003a002418782c5000633ca102cfcd003907de00e815b00120c3c16280031a0d056e00e86250c32056c0ec8faf011a41f4827831b05ad0766062801d000641ca0adc01d02b6065c00e80090616000c680826520ae34120cbcfaf2055056e0ad81659f5e40ac00e415b80da000c6828d0f1a02056c1f583e11a260c74688415b8416000c687807b003a002402a80a720861b3c68187b30de640a4187406d803a000c00486250c320c2c187831b20ba0b5a00ec003001219c4684807f02d200ac00e83bf1b01007600190611a1219c403f800902d2036400e802900da02340b2807b02b634b48418d43210e16547a281d9032e05fc6c481f1880e3cb410d419780aa065c05341d987be0fa481c8d7e832f015436787b30dc242b408f415b80064184684800902b605fc6c486d51fbe159a0adc06d1aae000c8308d090ce201fc004816901ca33a4046902d0d761f0c36e86cb04ca01ec06c8055014e04841ef83eb08aa14446c4406b8ce23d34001800900aa10046678cb700560cf47cb8d0b1a0a343468090031a0600e4062820b00d61aec3e186cb0de2029c80883e30aba34442e685e71a2902360048fdf19ad01b6001816500120154338808d1a1241847a2807f02d23cbc015806d00f209ac2ca8d8107820f7c1fa83ff02b636240bf87b882af000c7e0408d80060024338808d02b6342403f8169003a337400190611a123cbc02a83df0802101c2028d811b1235fc198815682b7000c00480bf018e33847ef8d1082af11740348365014b3f4435d408d87f61c4a036c003001219c46848d43001701fc0054065800600243388d0f1a8e002e8058168800700240368003017a03140638065014a335c6af807d02ae002c0468d5a82af0fec7e187d4814b3f34032c003018a355c03b806d0006025c05280651e8a031c004815700c214843a580bf1b0643346c083c50e7e1ecc39a86d521120cc46c4805506ca04f422b8d8482af02940368003017e031c0328d8319b63d148078d810b2a055c00180c71b060e246c541579a5a3d1433886210c3215e46bf85611919029600180c51aae000c05f815680cb000c062806507f61c4c6ab408d87123592032c003018e360a001c06d0012065c04683df014a056c0018d7b0362081411183f120763634846820b00c9000e0ad808d07be000c0cb800906160c3c2e98311057617640ec81f1105642fc19980a5063a07dc10b8fe91a69085e02a8f4683ef35741f58d6283e3065c001808d02b607641ef80a300da01dc3388d5f043634cc1058f4914e6085455741d987be00240ec81f1058e42fc6a383eb063a352a0adc08d03ee19c40ad41f7811a0f7c0fb9039217e35fc1f48d8083ef087c10b808d01460f7c00480550ce207dc7fb8d2d1b1235fc105851108ce115467a80df216a1b743e186bb05e107de04683df0ce20fa4817415b9e8a0fb40ad81f68447023400186711b4a0fb40fb8f4d1b3108167fd8d6683e30f7c667820509ed07666af8d8d1a7d02360cb806d011a088c1448d7b03620db40ec81f100cb015403286710c4218645398aaf0b8e08542ca85c1155a33247a6857883b3065c111828903620db46bd808d000601b403b81550012015433886210c320b1c0ec8d8d1a4e082c55785c7155a15e41b186ab19823ff435380a683b3000c0468223058e065c14481b106da35ec03b805507f20764053817d049107660048223061e0aec18583110006023416383f707f2065c14481b106da1b3c3d990c703b20a2e02a820b05150a26111808d0006065c004830f0592098c14482f310560cb4199c2c51aed0cb6111819700060024187808d0592098c14482f3105634e2179c2bb00ee34cc167821b19f61a2c38880df02f64272144c08d0592098c0048223061e0aec1858311000601dc02a820b1f621bd437887730f861b4c38280a7051205f42ec87110ba50b260048223011a000c0cb82c707f620ac6c68d4c858f) (ReplayFast.packedGroup 6 0x12dc3b287670eaa0ef41e087d51242107c423878312f621c434a87d3132521c61ec89990b16056c333893b0c3611dc2a9834b08811e0e39c8953099a01ec03b84b70ece0ef43ea892100ea16c43c148478b421c1438489928fab01ec03b873912a6133425b8767077a1f4427181190fa91f5e22586270aa51f5603d807508a61e541a5897b0b620f6a3e8c3d90952266239cc10b0e711e26215844a8e730f644cc87390f12259c269892109421ec23c4c73907b226643eb87888e73137433883d913321f444c986950d1216842dc85b70e0a21c44bd83c10e7218c417947d189ba19c43ea87d10d111f562d087d5108e1c244b348478faa16841ec899900f601d403c898d0ee60f043eb89210c660bcc39c83db10e20d3c2dd897a8faf128c3d847d580f601e43a083b30fa71dcc4c647d187b2266403b80790d2e1a644b388ff0b5a1c243a0903511a21f3e17f82f88f9b0fd406884188f9718cc26b82f28f9313043c947c78d2a1a223e2c7b9088d1f0e17986b50bc51eee31485588f730f1c19647b3899a146a3d8c4db085611321ecc3d90f5f1edc23843d987b225ec7db898d0e23169438847ab8ea61dfc27b861108811e3e26b8783869e0f6a3bcc07700f6106c215842912a624ec3bbc4f309751dce2d18776897312e4344472d885611421ecc4710f6e3edc25c871507b219e43b944b980f601e42d085b70ef2264a1ecc4710f6e1d8c1ec89670e5a12bc83187830c5e01ec03a878f05e20f6c1a584b90d121a7c47f82ff11a11e9e0f182b6897301dc03d86230ce211444a986fd12410f6623887b71f6e1d8c2578783097224843d5878f07b11c062c4855287b30d2c26987a700f601d41ec8709132616242a9852f0e011eb617482b88f571e0c23887b7095e1d8c25c892109a601ec03a878f07b512e603b807b09aa12e425b895309b60d64228459b8b520c6c1d9859a8f4f01ec03c85a10b6e264c4c687090ee21dda3d2c3590f3710a4227479586b2114a3c7c5a713191e3617983c10b391e2e214844c856b0a8c15a478989ae24823c1c10b10291dce3b988d08f03139c0ec477ba0c6151a3bcc98d0eef17042cd477380ee01e417c477187661d023b4c3591ea112de27584b6897301dc03d841b085612e44a9475f8e0e1dda3acc75508851d3e31b8ef90f6a1d3678786908e0301ec03c83cf0e011d2e3db8ef88e8f1a7434447458eea1ddc3a990630886183477c4743881a16b41ec473f8a7a14ec01746fd899e1bf239ed07106291ce618088d08e6b046415b47058b421c12398c27904851cbe2d086888e5b01dc03d84cb09b2137c4a986fd12411cae1ef84b88e3f3e7c77c471d893a086a389c1c103e11c2603d80750e111c4603d80790e051c3e83187928e1310341ec4707a0c63be2382c07b00f216dc4bd898d0e0714cc2ce42fd853e0bf2380c59d13191bf620f84b88df701f406680ba858b158c1df82c48df3012c04746f586ce029403346f3831203ac0b046f181e20582377c43109b213fc0d346ed81ca06040b581608dd3064c28746e780fa05da370c4e30d11196e023865a8bef05d42fb8325864a1a222fbc1750d1217dc14d46dd84aa024236dc41f0965152e019854a8d5b033c35646d585460ac2369c0d721291b4601980688d9f3dec18946cd8bd20a5a365c041011d1b162fb85f10d111ab602486ac8d7f011c04746b185361abe2dc825e8d5b094404846ab86560d92354c4d706651a9e20385d48d4b037407c424982421b8c12446a38be617bc344468ba06a0c6a33dc1c303d1198621f80fa8cbb0614183465b82e6033404743f787ee047a30bc4270665176e20a86028b9b16ac18e45c9838a15222e2c0cd0121164e3b084b28ad71b6c043456781a202421a0c333084e0c5219fc341067e18b212bc04904ae024216cc6950cdd0b46168861f05b1157e02c8c248a9b016c357454b80ea4202033c05500cd01a602a80688a9318c42a5421d80f208720acc07702b10da602d836886cf016c1b3408780ea021a1b2c05b06c90dae02d836a83eb01640fa41f980b207e20f9c05903e5048e02b81228243015c09043d7881a0f5a223c633088d11163198444888718cc22145478c5e1972290c62f0cc1110631984408a2318c42a644f78c62151a264c6310a91131e3dd87aa898b1eec3c544c38f761c3a260c7bb0f010c763e5831c895f1f2c3a144898f961c02113c7b3044d109e396872a88131cb438e43f38e5a1be21f0c77b0ef10f7e3bd8768878f1dec3ac43c58ef61d1a1e0c7a50f290efe3d2878c877b1e943a243bb8f4a1e0a145c7d705150ece3eb878e86fb1f5c3c442898e3e0a221b6c79b0ee10d8e3cd875e86731f1439743338fa619ea196c7d10cf50c763e4867a86371f1c33d42f38f9e19ea178c7cd0cf50b263d88616858f1ebc30b42c58f5a185a145c7a70c2d0a263a7842680231ac400842498d5a0042113c6a90021089606f822380ae3f8210fc4e30911086e34a8f5a812301f404841fd80c207f210bc0830775081604183be8403018410041ff80c207fa101c061040507de040822683e3020411241d98ce2130a0dac671098906c633884c6834f19c4260413180be04c2047c07d011d058e03f816282c301fc0b0416780fe059a0cbc671099105a63258f5e82cb1e94381415b8926193433341578a46)))) (q (q (q (ReplayFast.packedGroup 6 0x22c442c830111ee34a444e87f1112e125c446863309a60cb41e38f6b11222ecc4aa84e701ee065c69ec62b05652ece47b830109a618cc23b8bb28fe301f403f87f11a4634f25d9cbb30a3534f642c830119ce227444884e9111a107c3198d3c9a7f12a43354d3d9e4a2292694c1a90fe133f62478cf08fd7068c3f587f0901718ec23c871e8fd71fac0d18cfd092e202c694863d060218bc2688fa89a731edc2a34cfd8fd6068c67e4d359e1e1a3a67ec805053e18bc26b8cfc858f0b1c699c3c7088134c626b871e9a5f16dc3444cfd99fa2062696c3b11df934a62d488189a430a7c67e486d842a3a3a434c31d0f6e14823f5c2e910b234843f54867892a11b23f5c8670fd618f40d4886d1a5a107c69484dd10d134b623e84d3010601f477c87b70f7e1d4c1f084410a3a0f441e18dee9a4301f403f8d2109c61faa690cd210fd534a6041807f0836107c0d8886899eb33d419947458e8a146a693c5a710ed341e03e80810b76341a685c07d01020a346854d2580fa01fc691c4e31a4304640bb4d1f8c7a151a68ec65100d9346e2d488d69a33137c242878a91e302cc058808300fe23c428781b49a2718bc7d44cef8a66132240fc3b10965203620f8442892f020c03f84db092d16761d8859c892f10ac0d843cd892e0f346778023016204c44068ce7104920361778824892f33bc1e68023016204c4183849705da209224bc825016602c424b8cf10d0a1a5c34a88f10a1a174c405880d103e206427585c11dd1344617986b50bb9342e2dc825c85f716a410a82fb0b320f0438c4d0985e60eec27b4d0783c6097a677c3cd19de04743f88d058c7a0a7c16089050a8d33fe811868e99fb0c040e74cfb85e61ad42f04cf98c520ada4bfc97f0b5616944ce497f92fe168c4c24cf38c7a33ca67bcf590fb533d62048cd899e70b0477c89058d6e1f0247bc5a9114912d627584b491e3020c03f8617886206c21e6ccef004602c4098811d00fa01fc09e83cd11ee241430b868511e1241605881a3060d185e0d1861691ef01f403f868711e304cc0bb46178106000c7ba8689034a137467a861711ee23c467989048c2f0bfc30b4cf58106223444e8897114a11f4679c3b11dc523de474847d11ed185e31e829f1ef90f3601180b1027a04c47ba8cef010601f403f81a3026604ec18381770d0a132c678892f121e18cc17f8ded1d6e0c541e6861699df1fdc085802301621fdc09e81311eea22ec09d81a5119201f403f81770d0a13744628cef056533c6326866a99df020c30f866b11c6235c23e83b11d95131e26387da99db02a414b4ceb8d6a0bca3acc75905e11ee63dc844099d318bc38f4ce78c9a125c34c866a99cb071c0ff4ce380960242670c5a90b8e0c743ec8cd2839f16a410a831b206a0bd20e6c1cd039e18b266ec0d306460a4a1dbc0df076d336e08782b899af0f0c1e88df299a718fc3474cd181a633360c280ba9997061c05d4cc98b56259a413c8270f69331e2998f20998b1444661cf1f0a8d330618183149783017c5e04cbf89c212142148f70996f14cc2a44c8d8c5e3c1c1818f9e98bf0c0c13c8f28984b177c5e3c6b50f792f06031846a8d931b240434bb387c20cb2330c03d0cc12d0e26e817681f710fc03486d901f503c60788f12876f015c1db4b1580a200ba4ccc53f1327194c31640eb831203ac098476787be1f7c3b383c10b82165c305868c84ab095406780908fa3187c3e88f76931b11dc75d48d19e1e1a32423c4a71e951f463e8864f0c9a192c31a861f05da1f4c08982b103a6211c4c682ff060227e44eb89fb13820a7c20e81e311a228024c6c30905da27944ea8303137e076c4d5820112f707bc73149678a6213224aac41d08ee110a4a9c77d12a33c3c829493b8ac624861be877c91ff19e43ea48478226187c3e987d101ee193433c81af108e27a44f389ed0fab10743ea48478c3e0bb415881d302261f4c32686770602211c50589c3141e078c8298a110fb214c43bf84c8908f0c0430f82ed0562074c3e9864f0c9a19dc31a8847138a078c50f853109921df4787868f0b8e288a423c8ff108e277247fc41d0602074c14f884711a227240f18a3491a319dc33988718a623eea423c679108d1f46326864b0cf2187c3e882ff0fa6044c5018a21142606bc51b884788ee13b4829851b102b0f843ef47d588ee414c22187550fb51f4632587d102262eaa3e8c61f1eee1f443268bb9083a193c5a1867901ee110c3a88f0f1f0219345dc861d09ce13cc2768bc5179e136437681d88fa31f445f1861f13e21f4e176905a8fa31f445d5847d179e06944f847d188ea18747b989f08f27137c344478389be112a3bcc64f0b0e1a54334473988620762382c0e502c112e62e0868e87b3187c7bb43bd902a0f641de879709721c144c944b9877a1e5c03d80790fa50ef61ec85a1077a259c27087d10e72254c03b807b00ea0f141ef86fd12421de4225834b09a20f6a1ecc4b912f60ef44b384e10fa21ce44a983d9133201dc03d80790f0616344c985ab131a1dcc29987930f2e13041ef84f70dfa0d2c490877908951e0e1de896709c20f644cc86970fa2199c30c868889730ef44b384e107b2266434b87d10e72254c03b807b0b16056c333893b0c32108c27984bb0ece0f0425c43bd8fa21ce44a983d9133201dc03d8079099a) (ReplayFast.packedGroup 6 0x139c4134d95862a364e3928d91a0c611c2394c3e10e51363e02f81529b1b05fc22e81209b1709e418183189b1314e42a94d838d6a109c2ef86770625360610a8efe9aff018c02f86270c3611ca6bec5c319a5352631d8ef89077352441d4d7b88ba24ca6b9c269203935c64278279106935be4728279124d209e41384709adb16e4344454d840e15326b3c0ab05352036267880c91a33be446887b49ac714cc2d284c89ac314e42aa4d5f8c4e186c2374985930a36d22bbc53109ed15ce2bb861b0ae5357631b868c9ab711542874d59897a14321dbc17b076d1bd626d8688801f134c28d4005801e001437a4d578b6e154a44bc5b3112d1b4e25486d29aa713348124d479a8e20e26a5c64f05ca1faa690c5bb0d111b4e69086d29a8b107422046d38da60bb476946d38da6102c031805d1a8a20f41d4858d081a213a6a2cd5305d61a64335864b0c3e33c46a78f6f1a96348c6a284771a8d354e02f805d05da054c0858f349a9f193c17089289a9701846908e6e9a9323ac13e89429a3702dc05a806300be143c68d850c9a8f247c0f7888a9a8b22640f789649a8722644b281ef10791b4e17684a91a42017c031846b00c23b4c7678ec71c2239bc22d86d30c96193c691c939111e07bc41d46d39da6018c763805f1c22116c235866b0cda086c34c894311d61b4c41d827d1d39348605b80b500c6017c287850d0c9a346e218846e99cf3b1c2b08ed8933b3e044cac313131f109c3f04985840e36f24bfc4dd0d1125a6030805d1b62395c1068e3c9283082c1048e42927b16ec0f187bb056124a6030805f05460b5a46ec5bb0ab5157e29c8574800f1b0439b80068a9b09942af41f38a9a07ca46bc17b1ef9234e50f847b1469233e19e8ac291833e540fe412382f6037c0914601868e18b20fcc26903f117f62fe86830c0122c60b8870491571edc3bf84f6914b195431643f7874e0fdc1d548a38a6613da450c2df1f151e460c282208ecf168c27587670c2218343c885968ecf13ac2d18767111910f6308843d0a911f5626987d4913b14e46904891854e042415b488d899a13ac25948738b7e14dc2cb484d86aa0d7401748498b660c0c0ea8275048d198e24d87b08ba3005417480b30162213444e85d110920c3c2eb85c31d8117461748015109a227434c85d11146198c45088730a6216ac66484f703a60ac430f834f0cd61274446487385d20054426889d0ba2198c45085ab114621cc34c877f0f3e0ba4058830f064e09bc2ef46639a0e00522e8c5d1109a0ba405980b119ce24f40d7830f0a1e25a42768ebc8ba307bc174884d1122005468580b30ba20ba4426889d004a07f41e680b1004e193408f830f1cf2198c7048e7b1cea39dc2df845b1281227668588ab1a0e342c4c289950d32267429b897f113a1df44b384f703a60ac430f834f0cd61274494489d932a267429b864710a207bc1be88858b8e158a426c0151a162134683858e90bb394c73485951ce5213601281fd002a342c174884d1156214442e8994909b005468582e9110a2124059884d0ba216fc76d4885802a342c17480b3010602044428e8f1d9a17444c785951db5221600a8d0b05d202cc2e8802503fa21744398eda90ef13043d048738b7e229242ec1ef1ce11fde32587eb8d3219a22f8c40d0bc508de1a5844e802b17c43f588e3002a0ba4442863d0a8e1fdc317885d1a361edc18e88dd10ba02a403e808110660a5c13b8de9046e3a0a42cc359074d1fde42c87f71191005617485f10fd6238c317888510ba346c00a88731192347c42c87b7063a01f40408e8f046e37c2439c5f10fef06a43fb485989a6133445d8497118920267478df1045e3a7a00ac2e90be221744428015004a07f4419880903de234c2bd88cf03d20754058830f1c91202642e808300fa005404080251ca63774734822f046a395c71e85f503d2153c73583c31cc91fae2f8885d110a0ba400a80250d3222740d787eb0cd2161446988090b0a234c42e80b30152020c04088dd10660a5c13b81ef1cb6394446b85d10b2a3982404c587119e07a441981d503de38f23f5c0b30c9a192c42c8f3f1182234c45888d70bae171c76c45f185d217c434f87eb1012129c3358877016602c432588730bae0c3c2e38ec090130ba40d480b10102206410a830f1d151fae2f881a90fd620922f8c7eb101217c403e807f1a462092690c57f0aa521b632385371e451fc626986331a4117c63f5880905d202cc054886d083217c42c48d428be31fac40488810fe221b405980a90832268410a85b512ee24bc269863306020a7c2f88d451a8e09bc78e4d478d3a17ec2db898b069e14cc17a854909821c5a6a2c69d05d202c42f68d288be31fac4d087eb125e2204174807d004e005404082151a8a16dc2f8898b06c20d3c743823b1bc935160e98d431a8315544d3c629056121b617487eb101222044bb80811a82269c6a1858910da26826a1c855125e22040138015004a262c1b081e9069e07547254d41810210344d082151d19225e0ea85109013068c44b82e919ce202269fc5310c623c8a694c30f064d2ece2498cf091ef020c03f84dd0369225e22a82e9016602c444b8509061e3af4458c4ed09e6253a44ec02503f9225e174845510b2224634c8d3e90b302cc058808300fe187428781968fe31fac174808300fe)) (q (ReplayFast.packedGroup 6 0x3c8e249866c847314cc2ef822d04723c8c87d50fd821a128422650fb8a66166287cc5370c8e16fc87bc1ef0ac543d61b78348a017402c17850098b4e4022879cfab0a2143c61a78d32a1df03dc23a8442a1db11b423784030a1943ae08582b69ef7133c20f82b70ab203dc7bd50e988663c9a743c27d1d0d439e2c5815a99f702e420c477584f20c0c67d45198eea1f6428c50e584f209dc542505b85d2416a871c58b21a1438613b85dea1bf10cc31650dd881a09dc74350db8b82426a86ccfbd0e65435e1708f8aa1ab0454869c1e7056d146632084ed0a31434625482ef85de3ce2867c4ed1ec5295613e8a548bc310342f050cd909a154a865c5c11f8143261ae8556a18f09d44ce50c38b82190c34650c187fe085a85fc7bd077e158a83ac5391fd11c062db87008dff0de41d442278372089c37f9074a17b14e42ab4fe986f23fa285dc3c90bc13fce2db8ff2a17316dc2ad4c3b89ae30ea583c5b50b4e2c1a2e2c5c502ed42de2e085dc987713542688c3a932714e44c9488d8762223225ac41f096942d62d385b5163d36963218da48a1704cc28550b384ea0c4a858c3ff214d06860d08ce302ed42be29b85bf0b311b9e03f86e6a15b18f431d8b4ca15702bc14b4f1986361d8478c50a7867a085a851c5c11ab91d9e1d887669663169c59850a1992616a458b5091a12216a42d18b34a13f169c2da8b32a13b138c086849f08a5426e6128470a133170c2ee48d189da11ec468509789a22dc284ac5c10b2e182c347509389523cda848ccbd0b5e2cca598c5ad0b6a2cc2847c33d040942362668a2ea11716f42fd5089948216cc4e7508789a2135464250858ca61504316508389e613ac6354c7f89a231fa840c9fd099a27fa83fc34b198541de78f8ef8a0e716dc29c857b0aa541c62d285a9139540ee2d2903aa0c3135451e505d893e113282cc51520af0c544c78f80a0ab135451a505189aa27fa827c2751e513cc62dc8f309987169466188a29a67228c3c2cd330f09406e20e8c608a331a3480d8518a09b16c41a787b8a097171c31f868ca0930d3c3d5504383aa3c82820c6950b1a19ba81dc5a915ed40e620085f8a0631634254866ea05f10741454ff99ff21e12816c5310c723c822fec5bd0bf940ae4ca8fc0a053194c16b481589da20523dcc6330f71409e2c08668a03f19540958866a03b19441bc8468a037102c2de85f8a03318e42a35017881616f42ff45fd84de17f2300c3450c01404e2bd8ff30ae6392c7cd501182aa0762631c47908fa318a807c5370b8e165a806c4150bf1402e2608d0ca01316c42da8b24a00f16242aa500589ae135450750038092023a800c26f04b53ffe1fa852c9ffb081c1894ffb81a2023a7fcc3c7088d3fde2c185729feb0d1c2a14ff38a7215ec2aa4fed87ea085a7f5c5b111553fa6328856e9fcf0d0c1fe8216808b0e8402283a89fcb11e450e4fe38c6e18fc6574fe188f2319a7efc5330b4a07160e284c89fb719442bc4fcb8c8213cc812475f81720c3228dc75f0a351c1e31b8706928725bc27689428e3f18ec38f4fc5805207da7d2c0b91f491c0e2d287029f8704ac7654fc18c861a3a7ddc65108d13ed629b86390f5234e27d8cf650df93ebe2228fab878e1e127d4c347067a154a7d2c1f7005a2b0a7d1cf631f4336443ed4f9f886a00ba7bec6270c3611a27bdc34b088936262be8d889ee31e7c2ee4f638c7e170c3464f5f9992177c10385629ea319342498468911b107c44686371ea13d6e21a862c9eb313cc6324f539e1e3e027a8cf630a8d3d2e00f81f69e9316946634f478a3a3d167a985208b3f14dc2e3859e902b414c40a800e9e7f16142b84f3b8b823c42799c73d1e0d3cc61468de89e5f14cc72d4f238f921322774c6371a25396e31b8f209b331c3c3b9478d8c621e326acc63f03de369268bc5c10505343e83c868e8f1b1694299878c8e3f11ec38f4007818e001a17dc30105f50c8e06983229a1b169472d47678b821d9a3bbc4230eed12de26684b68e1316b438445db8d36176a681c18d1ab1340668c8d98996f169465b48738b4621ca4aac4d312a91b7606886dc999f01dc338807b1a1e3d3468680791a06420c6808ccf1a2e188430c8ee89e3b017c030902b000533f634b8cfc9a4f16d46934f1b8216228277ec24f1dfa024400c81f0800b15840024efd815e07c401682169dd315842bc83bc9dc7103428c42439e36090a76cc48708953b3e24482429d9712542354ec783aa16cc4b34323864606ca74ec1bf04013a3631485749d0f178c5e385209cf718ac16b43698d7601a20f9c32b06d1001600281f283f306ec0fc4e7993ce0bfc4fc4e7785fe27ea730cecd1db616547474e5b869e32da658c5ad0b4e16c46584e5189be1132725c6530a7215ba43bc34f18a91b2601986c88d9721dc2ef40cb81961b2a724c9cb069e270a0e0c1c103d1390e21581d89c23150401748d18c6e23426f4c69d0bfd37960e381f08d9302fc36480669ab30ffc6ac46d98d2a0bb433440ff86c210ec03486d901fd36f62708db58d3635b26d4c18f061936962e1868f0fb6130c26282bf0c26158a49dc5311992170c49d4da38b6213da455c6390a6222ac2a34da18b623c826cfc16d011d03f609086df1f7a03f22a6c1b70a99366e5e089329b33017c031846b016e02d43d8850c9b2f) (ReplayFast.packedGroup 6 0x1a22704c4db1c85365e4c791649a87199448586d30c9a2f1e27688ea9253134c6a289290a3925ce031805f1d96223a4b5cec10ac23ad24b2c4d51dc5258e271810d20b924ce2988da09263127c3d849298696102c1d149178cca13b4275893091e70d64380451b89a611f428d48c7978e151a435c29d051520f62e18e168ccb20f443589731a9e199443589730b1a1b64463866510d625cc10d89330da602d4031806100be192c1868d431cea117470448c78cca21ac868897290d724a44b2886b11e618e42a387c1084e459446348ab853e0afa435c66512d616244b185b110d61a742dc892912ca14c431c8f1d0156004c4558f21069e074c48b868921d2138c047486b92522594332896b0b12258c298863910d616cc8214d7b8b721a7414685fa92d725ac6cb806300be3b2a4b5c92912ca18e42a387b51e1e02dc031805f126625ac2eb85c72096387422e8eee925324a4332496f8f6e1d4c6a2492980c601842c1916d0ae5226632989288ccb199405b85d28ccb19944b7889912e61b4c75589650b861a64031805f2362258c2c590e71c3a35ec77751b19d56259431f8f5f8b8635f4756c5310b561f643ed87dd0efe131435a8f5e9d57018c03085850ae522664b788991d5625926dbc2770b5e426a44cc96f00c2018c31b84710f6a3c3c3858db71fb624cc2bc86530cca1a444638899016a018c14f830f058211741748eb49b6f18dc03080630ae615fc4b185ab00ba14bc790896b0b82426c10682071b6d19964b788f304fa199403080630ae615fc4b185ab0b0a25cc84d85c112d519964b788f301560a6c4b2866512e63aae31c85470f6a382e7878d7c9b370d643c4466584fa3aac031805f0da6139c2e18ead1d42382c22e86651b353aae03180611d623aac2b08e5ea35f16dc1ac889c839b07340fb493b8c7e24ea003c3e3000d123e326848ea23b169488e50fd89c643f2451c5a511451c2626a8708a257137489551918b7646423c4c4db0f113c363278f0c81ff00d407f45f781a217da01cc03900d10ede03b83b6a35b0de424a83a8a35718c418e4e8789a20bc2247c48f0ccd299e7438a66a35309f4794504781aa411a8d3c1d30a21469624d8e50a347175c2fc51a18b4e16b465e519f89d63e028cec12f05ad45768aa915ca337187430f80f4a33314ec1ab8552a32f064c18551958ca615d28a7c35f229d464e2d3871f89aa1c7a8c8c53d03ba15528a9d08322a632128c7cdbf0416398a8c6c53d200d462e2198348a1bf195486f518983ee097a8c3c1bf1f1d26661518998a30b085411f51839c9a37c411a8e8ea3030434331517f84560c4a8bec357085a11427adc6511eb545ee26b84d51895401e2db9006a2f319c48aa88a48c2f185c0da917787f2143a8bac4d30a3945ce0548292a2e302ac149512b82be44aa452c431114945be0578292a2db16f4141516b85d244fa8b4ca9503de31128b0c0db024143a61468260a16742cc8b0423d860608f2859d15d21d13a6e18190b29b8b371474d820b1cd9459e0ff8f8ea2cb0bfc18a516385fe33628b0c2a3114944d61808cd89e87137421c815f1e8643040d84f4389ba44d40ec821702be3d0a80dd10f203631026ddc15d03b136b632991550c5933863198ce099ef190c67b8f80928336ec6d689411c7908f613a823ca2bf0b5c077862ca2bb19547ad515b8aaa18a429d853d056e4566082802ea2af0a94153802e90d318bc4345155855245527dac62f1f69452e21891349b77452c6dd5155855600ba8a9c4ed18c14546273913485f30bfc348907905f1453e1ab810d229b224415b82a5005d452e10682071b613cce17f8f32a293046415c514789da209a8a2cdc71d3e082c738514382ee0654789514183c609827c7c6551f1d44fe08582b89b77395c4a08dbaa27b3af42588e30a27705d434440e989861f6a073c0e701d218b288bc637222d44e6271814f089944de0c3850ea26b13740d35133918e13b445e5131853e3d3e0f78f4ea25f09f44ce40ed81da11ba896cabb03de3292895c43903b144a62d68ce8a24f135c7944d318c5e11e469851258b5a344a7d0cfa11ab9448e009802100ba018c890c3610745447e21b8216a0ff41fc22946c984761b2288ec5330b2d42a620090a8a237194c2b8511989a230fa7b8c77f1ee1445e320864316dd44564c7868e9f27192c34b84a31f25444e8118d7ca223134426b8c40a21f107c2118c38a21b135c621510b89c61132827c303209d30c623d8c308e3f18bc38f4f1789d6190c7c087d9204a1d8c3048f169e33134478c4e118ca218b429fc53f1c214426842802e8eb718f4880445f8eb6117a880c5330b4a410a383d0530e0e1f6a580c47b08fa2c0287dc34b08a5431e18190c69e3f169478f502f890e1e2a7efd02f0ef933be1bc83a0971b122439144b58b661694599423989a613ac25a8b8d1f0108ce2d9863104660c7418d8fdf0f3e0ecc2ef822b21f508ce11c879f0efe3edc677823321f5402e318900a9e3f3be478f8ceea0571dfc3a98cef2202110a77dcfab1a1934d63c383f31df5164e2c9877c8f3b34d43ce436d8b8240aa00ec01d06da13f2883c5a504fa1b2c67750a9810642a2882c4c11991440e13a8a94a1a31634868415b8b0a056a813c6950c9e0b84813510181ee41ba10dc64d0926086a87fc27d0bbd))) (q (q (ReplayFast.packedGroup 6 0xd6c22752218b5a488292cc63f1ec7170c7568f628eb318cc3ac52578c8241ec4c7869088970d4c2254c25984a151a6cdc4991b35412626b9048a4ab0de4328842908d13da63258f68a1ef170c666c53121ed1e0e1fd8ccc8a17142c3c150938b0a424a909c69d2425494e2be8d4aa4a3494465d85c7197949462e085c31971493e328846ea49b16942d98afa9b770b7c8dc810f1f15221629b88848a0b14146dd46cb84ee1b2a7b8c5ab0b823dc4451479d8f3a17727e7c0791f9d142e285852c8ac7170c6be91b10ac5492e2c3924a9f2b3e5416b524b8b6e1552924c2e10da9491e17592458562187c33552438b864882920c9510ea148fe298921aa1670a8c859523d853e1ea291dc1d30da948e63d084c521ed461e8c390e6902b11dc40a52378a421f042139164a46b11ec6a449e588ee11022f5c4d7204917962f585e50d110b26298864505911f162b48202831b06344e082ff137d0636181830113c9059e31987c482c305840b3818d034d3b8608a81050a7d1cce1e883cb1dc1025e39986bd06ca025c03452339e9a0e8c1fa8ac282ef037407d4049809a01240bb5231842a42ba884c2a31332442237ac5b90de948be39f81e31ea5058e07281629ff7011c7fd522d81ca059a915c29d20dd48460f187bb8d0e48443dd82b6a453455c001862c80db12540364b138b6a16c458952278b6a2c62912c47d19d1488e014801703d11b2e2d785c30d963b1a910c40d0bb92abe557853315553a067408e4f0412373a107c54704fa083a336c4a90c9e19b290fc69d0b720a34301521da2ae0ada67cccf90aad486e1a78da2a1a718ac86950c98a7215fc86451bda37a439a90cc1e1022a0ada6f5c12b0922379c0fd92171bd610cc1bd846ea42f0b7c36a4deb85be37ac026804302a537ae01781011141379e15182df1f1d376e1bc855e99970bfc4f5423581060ffc665422b846a37ac6ed822b1bcd48563418326990331742768c80a4270a34193521186ae0d7c224914ca34f0a9c08287a6a15f168c8574fbf86b2113c31387009ea716ec2ac477b9ea61ed2392c77b0e490bd610a829f06020bd23c0d13502aa1e043a74e898696469a723c479088310741a784d70881390600b81050b8908ee0f0811b056d08d611d8e89046a391a11dc23b045e39022b3c56700363fb20dbc47b08fa2faa033d0e7040500de0db803700cd3e567ca81fe962b0ffc25e8ac28d730bfc35c40679f7e019a19fc33f1629483e05785d4a41b304c23e8bee9b7713746dd487790ee32ba905c05106c142960638411214a01a2904c00d06c9481e7268e710412371a78cc50d11e202ea698c5b504892d0e2d38f18900b132c402810b0dcd0ad616f82b4839f0bfc14f81ce926b18ec698491980fa01fc5a14913922611e423e89349227244c23d8918a40b103428e5203883a11e42214f619e0e3d8477f47938d361e4a402c4d7100948061ac8ed8a3ff137c24c8794929f134426a894e8d5f01f404086aea3fb0bb479151fb8ce213643444c5f8b5e317a8fcc21511c52566058830a918b231410a8958a3ef02c400a83069d1b187c74651f58862065a8f9c5c11b6d47c630f82b0a3df16e43e342219e96088283bd077114547b650c84d3147947ae2698a10a3d327ac26789e6a3cf13544f64c8389aa134464140cf84be033c047508da11a28e28f2c5a319d1445688a9164a3c714b434385f8a3c30d3c45151df8b56177a8eec48d09fe14b28edcd0b002907d61ba846e836f06dc10481f48ebb16ac66242899fa21d72052c0a51c2d00461448010a3b3144c20c51d78a62342201cc0c70071475620283a8a3a7105c30151d186f23f6a810c4b92042358a87bc64721ed3ea67d482168ef30b843bc500185fe3bfc18982132001473e17f8f28a30b072415847ab860246123a5c7ab0e95473615282b0a2bb16ec0f18d609cbf16ec2aa4e3fa2ba00ba6d7c63d120b36bc48284709b5f07bc45549859c7e26146d74e3f9c7e082c1048e469c7f38fc1068e5e9f0b19547c246f58ce21bd26aec4eb1ab9117e20e864120a613b423b845ea39701242b34593899e107c299834f1b460ec42c951c9853e0bd28e3c423103d411e27184509db310a476c50238102411a716c07900ee38b2002c3f10009231e2d188c70782165c84a86072045231e3ee82f30c0a1a3a35cc6b91dfd0b2e46385e2810f080c0ff82cb1f2900ce0198086a38b037c090436786620fa41b34fad87ea429a6e9c07900ee374a131c07904c608ac7d64f2b8b76154a0c8c1911e55470e29c857d0aa9071e0e381fca3830ff41a1811ea37f02348dec2a305ba013415943d387a6091a6c1c5c31afa09f43ee8d830fc146ee86285d4a1630d1c0d881d92162155a161c05700b20b0a7ffc5b904b514062808fff034d1ece27487b2891f1a5c2474f238c9a3c8a8dcd157005e0404159518785be0a8c8c390d0a36f044c24f844e8d1b18e42e3868c868f189c0ec81b1068e4302263c4c70d2146d633884dd0f8d11b6315861f08d946ce08c87b08edb13f40ac8fd70ed946c61df87dc9e6316f47984cc99afa4084664516785ba3e2a873c2dd0da9434616f9166a0bb1a5c251866692df11e44b78520a08715847644ee38b6232ca755c18102c139d61f786aa9c870f8c22d86aa9c2f0fa4198836481f700d407d43218642) (ReplayFast.packedGroup 6 0x2d41868ebe82b7123c47e85dd121618e41f5854d0b1e241c41a80ab0536056c031806100ba25040f1885f0b5e09dc74b8e570ac230922eec54d07d602ac14d8835091e23f4483815b1a9e162c44388f903de25a40e9893a8a9b0fac0ad80ab00c2017441a829b2289123e1f5815b016a02ac030805d106a0a6c44c830d231e3a521f5c48f11fa160c2a681d3106a123c47e806100c6160c2b9890107d618dc0ad805d228a45c42f6915d075223e423a8f1e8a9b056c030805d240e20d2247c48f106a0fac0ad88b30daa36bc443448f891e162447c83eb03a618e4499448f82b6123c031806124b513ee80c8531217d123e2ae848e89f3137c296448f816e175a1f5c90b0d2a056c2c688471a8619a213fc5a52055056e1f5815b04fe4a1424a88ea84ff199413f928311d509fe031805f1782357c2738d1b178e350a0adc3eb04fe23ac246815a84ff129433183eb091e242c2ec80b700c6017c41e827f0aba170c2ea8eed08ba386a13fc4f909f618dc47e827f0b7a239213fc06300be09fc70c845d1dd509fe47e8ef90f7a1ad43f1806300c201742bf88f9106a16ac8ef85dd04fe102c1d1834b0eba15341068db291cb018c030805d0ae620d42bf88f90b56239484d8dcd041639fa472c5c1120120f633183eb091e242c31b8ef90f6a3c3c777448f8bb202dc031805f1f26128c47e85d502b618fc2e188eb1dda386c22e848f1de9198e1f585d9016e018c02f847502b623ac331890b1f2635fc47e85d508ae116441e466387d611d40ad88eb08f2239432085470f6a3c3c77784f311da050c3314eef87d6428c4804e1d8226198a6bfc3eb08ea056c47585d9016e3e4c47e85d50b861904031805f091e3bbc22d8e1c891f162c47c8f631069056e031805f1782357c2738bc71216123c34b815b0b1620d447e925911f12f1e3fc8fa311f91fe603180611f423f6a1f5c3eb034a1fe21f5c7f9120e19945e3890b1afe3fac1f588ea9fd7451c3324bc78cca086c5e386d29aff135420586371fd6239423e8ef91eaa1edc27384ed11d62f046bf839d0722355c79688f89fd718dc7f58f5509ce13b4475848717813fae23d8f7511d50fae24a821b1216018c02e83eb074616242c1834b11f23fac47e52858cca4a0e27686d3228e242a939c63b0c7a223a7b7c30113a515d6314861f0c4a18ac46085748faf127c227cf6f0c52187c312862b02260ba47c5844f1b1e1f5c1e688c10ba2054c1cd83850ae9363e02e8d8e8faf3dbc31582e90fae49ca940c5b510d149ce6d391b906a649ca3ebc2a51edd199e2c58359093a199c34186850fad49fe2718452879f16fc1e785dc8ed3186c30e849d0ed12c2e58582009f7f127c7df527d9b5e2b5a585c53d037e1552580cb01161611e4581527b91461f2488e4a1d945213cc50e4e998b2a3a6293cc62b056d376664584eb193d03a60748f8085ab01d403d8dd882c701fc16a899902c5231e2e088c68acb0df42b24e3f8caa11bc6af86230c5638fa93bc27504fa2cd286fc6310c66314224cc4991dcb137c2294edf9e021142038c071083138fe86f8e3e9dbb3b7c22e84591db93b7e76f845b1dc949d61fd85d286a310fc01e83509c1f115c70749998ce22662939cf01236d26663168439887226627cfc06d08663e7a4ccc437005d15ae23e8a9a8183030401d856a868b0d144cc527188f211f454f526f959a298413c8a8ea4db06fc0fe814111410a66069831f053149ae26a89b4843b30dc6558c7d08ee316a0ddc1bb04d208722cbc45923890f3e1e783c30b2d496e76d90431ce1471e26b8a188ad703742b550e9819a400a866c5bb0b1243348c8884c9ff3135c1a78ff9243512d625a8b290b5232ca869c63f09d61a42367c6cf22613d967b284b6901b20343db4d618afe358262bc5a718ad43362a9873f03ca156a81bd19121990fae03183a8803b01dc25883eb00390fb61f69036901b1d4c40650a98636409481a860f210941264fc84d313fd408e5f885c717e53f362ac83830aa93ece30f846e9f070e441bf8d5e9ed3187c312862b039905860b081b08e9f13ac3a74f43820604440174f2d8b6241223c1c0d50f05221631f888480db194403647ab8b521eaa73ac4d1238d140626c85009ba700a47a14da7893e496a6cec6991ed11bd634e86f48cdb0b9c3364d658236434a126c24d1f051b4605f86d09a9b0a347ff4d1588ae39d23d2c4870f4923162dc90e8905705ac916428780ea374a0c4c1891f6506160c280d50ce242a44158f1d0f06367403f8d151e5a369c2588fcd1aca01f433f902304ba0a1c4628d4c81a3034437c45fb814217ea78bc4cd1e2d202e319880a858f18cc163515f8556457a934c5b9231143c62d290f0a01716c480550958b4642523bac5af0ee943762da90dc9a6716946994f43802e3d0a89cc10d2271421617f82f6914b19c4452474389aa1d0a154c2a92109499e1e18eb6a4cb145c75c5263819a1be26cfc0cd1b3d47160bd91c4806708bc0194e7b8c3a39ea809c5b70b960ddc80952478d32491a837d06f0a211d2e26a834f08fa1d2a817c113205d498626a85b106391e5624f8794a40b135490246e18b721b82261c4c3057d352e2c38d4aa3a71a7414885b70b12474a2afc64b0abe3e6c6b0525f8c76146a3fbc5850fed497621589629f4316f47d0525b8222)) (q (ReplayFast.packedGroup 6 0x17424a80ff0cca018403188bc80c30014174805d092a02d407f8665028a0acc30f862900c2018e27680b680c3018c030888f1b5e3c5449c40b7800a0ba402e84950502050c07f81b30cc902d602e8495000a0ba407f86630cca02dc05a850f09da0c3c75e405d8286208407f800505d20a0402e866508fa050c400430d92561f544a3405d800a0ba4002806100ba371418f8eba803f007c15b42af82321cd431590468423046439a862b0899083e34e8d2e8367208428d880082df0e7473840c181820ada0adc2e90009050e0d1800481ff06bc00240c18c563942055c4db0e59017e1f18364804312ac561401f8c561142008c4ad0021004e181917f1dfd003e2d38d12800b001416f8005001e03040b781d30026007c317863d055e078c010805f06b21d1202fc15b00c6018441c892710c60c5c10785af184a351c2de857f0ae50086055829302b616dc2c48fbf0bb620e443185b50cca0c0c13a84d51e51007e00980c1003e0c542c487291255007e06080050366004c0b7800f000a127c394857f0b16265c35182af1a01004e0b781d30182001405580210026007c0f482af05da103c429892b130e127c3d88d010e8a251c1a585b100be0a6c4d181430e9614443c3877f07e61e7c10885e3018e03fa02fc94712ba3c7405b80b500c6017c2dc87930cca1424274830d1dba3852207c013003e05bc0f48005055e074c060800f0c7a103c247891b0a8e1edc3bf8d631245123e2dc8f1d093e1ec46808793122e18f43bd8546881f003c31e816f000a0abc0e980ab0536123c24f8d010e8a0d2c20789810b623312207c34b0c7a056c01080130b5a1d7449b88431a3e09f43de82cb0e961bdc20780ff04211d1684e84991e69123e007863d02b6004c00f816f03d208a40e980c100c6018402e891b1072249c2d58d1f04fa1d742478c251e421ed43e082cb069616f42978f0f084e102c8e883a3094a3e0483d91328e53018c02e849f10b11ace31e8d128d47001417681430e8906ce176892a82df05bc060880102de02d40558113036649e48d2416f818200140b782ed02160adc495862b12c505be0b780c1001e056c08582b70c56258c45b8d1f05fe1aca2f6c49f0a3b3dcc3158734862f35bc431416f82de03040ad810b056e18ac4b1883904ea218a0b7c26f02de16e47a5825a82df03040ad810b056e18ac4b1883904fa249a060c00f0bda0c5c060816f0a3a018c02f810b056e18ac30f86a308ea11e4237883a8d4718f477c87b71e5a1f0421387b70e2a056c3948d71105e210c35188288e531f0421387b70e2a056c13e827511b2260443c86a38b76400228ec16f001e030431e831704de17b40d2866508fa042c15b8629200e14742c186a3108625e448288ca8d4718f42ee451d82b6018402e89851e6620ba0b7c5ed034a001400780c102de18f4332847d1df21efc1f084d3087614722a6cef91e5a1eda28ec14f0a3a102c2a6416f801e03040ad83170bda05bc3db86a30cca11f4394884f04ea21e40f18f2d13011ca623e815b04f209f441481e31e5a210a351c1a50bd905be783847d034a1992060c3170182050e002815b05da1ca44d140c1862a0c5c13785ed0876003c002815b029e050c429827510fa1f8c2c1899703de15342c4898710fa16e478e80610be61a8c1c9913b02de0d3c6ef8e21018237ea3f1c06300c201740108013130a0e9c0f18360862f17b418b81a5102a199218bc315001e17b418b815b00c6017c4a38ecb09ce1f8c4ce431782b618f40d2866508fa3be43e08427062d1f8e17f88de8cc712a424a89468bdb018c02f85ed0cc61f8c40d8807092a3b2c6af84e70ff23e8c40947e39e6a198c23c87e30bda12946b380b5061a3a923f1c5ed02b61f9413e881a8f670254034474b80c6017c7008df708b637fa3a2c9470156018c030805f10a60a6c0f78e051cb2116c72e472984fa214a331c315104117b621d8f35094a10542a645dd8b621d2a2a6c06300ba0ea42c49122801f003c3f6431585da0012007c1a50cca00140a78143062a223c4b98d0109ce222c36988ad08fa3d140074315800a050c0a78665062a0bb4456431580c6017491a847b0f6e1efc3a983e10f66224c3d88929111503e62d891d6800b03e40ad8005062a15342ee8665122248d43e0842722ca22da2eec315016a02ac24a8d8f021606ca2a6c0b50156127c6c7810d03650c562a6800581f200144958281893e044c6c740f9800a03e414084a51b1e042c410428182b6001407c80b500c6017c02e86650bba3c6c085815308ea125446f8307128e0bfc7068eb5062a117414045dd800a208407cc0f90cca15362528d8f0a9a042c0ad82ff0fe515366ca815a81f303e42898f1b1e6903e623e815b01f215349398ef90f82109c8b288bc8a9b11f4269806300be12547658d8f09ce03dc3a240f9883a134c23e8d490f6e1d4c2218d45007a1efc1f084550a2602d4055805f0a3614742a680390d7a3ef40d983d101f2036c06e8dd102da380a28dd2730a351536031805f00ba36ac22e8dc0891f074c48f8863205a078c48d43eb823234f482342818e52003a002cd4f000909ce325866a800b056c1f585850b1a02d41868273016e1754055829b000909ce03088a7132225ec427400580c6018402e8e951d823ad46df8e6304fa09cc140800487d7) (q (ReplayFast.packedGroup 6 0x27ca6ffc6510c5237fc3964e039906228c26a8c7e920f058410b80b90e0a241a6efcc3b10d134066ef8d7a8bfb17f426b8d0087d73a241f54e0183a63c7a6ffc37b0af137ee2668a2a9bef13545bd4deb8fb212e26efcd171afd376e2688a2e927f0d6c1a9893e935718bc1788d130982182c31d863d09ee2d9a4cbc997135537464f78301139537066e089ee9b9b27d418089d09b830bfc50045738a720ca461388f9080215ca6ddc4d709aa2a525c0c119055e411c0f38b809b67171c7884dad890e49526d5c1e7219136762ba83730e5903b6076862c9b2313444d94d8f89ae284a6bfc4d71429240626b89009af7135c50b4d73a4ea41d263cc5a718f135c68c881fd83fa306228dc4e3023211441ad83530a361c1a6b7c3592171146e0ed844b8a36112a414c113056d112e24f844d093e112c4144d67978613a45db4d5388fa11ec61a4ae79042078c6a4841782020ada148c4170521245e48b830305fe2b9a4cacb9f19d10bee14f82fa9237265448d4d4f9826134c5f74c6389ae2842475cc6311d52f0631c8bc0990332042758f589a9318a415282a71a8f1bdc380481f883e207a6a1c4d522192df64918a0093e3273418089f096bb26b418189a88de72df423e8b5c834f10c439c81a70de63f9c2354d418e0a0aca69ec301172d34d608c83eb056634ce1ad83530e59348e6e985609a3f135426b8b5a9a372dfc2698b5e825304a4036411585620ae408a872c82b7056c15b4b3782b61cb41594ad18326063c2354acf95a20c0c17f8ace95a32cdc1808ad09a13135c4fc4d019a022bba2fecf070f82109c78885fd062534065c882f517e524c6089893099a3493481d8c1e998b41c48444ca7821e1cb262bc4d513b928e626a8a389863135c4ec4c2589ae26ba60cc6511bb52f1e2ba81250fd92f0631d863d16d12e7e2da85a71655121627f8484926724cc12d425d819a09725cdc4df205d2e060ef851a8423138c08c917d042211342178560968f05843d84b1b89a228c257cc4d114552bde26a8b1a95d713545e64ae595ca0bfc1818aea95cb2bf41808b9e95b72b6c1808b469587329c60c8b81164226445e949a389a22d624ccc5f906fe15ca4cbc3011351265617f830315c9264610a8f60864f1a74193819b0cc5261e2d68c569303265425c497b89aa135c622497989ae1354624493f8a3624fa4b9c02b1025140624686ef0a02085a4b4c5bb228115ae2b58ab892bb077c0f3851b236d251e2dd881a81af035c14b48e5a4e2239247cc8f90aad250e06a84188dff123437f493f905246921fbd16f23450b8e1ac909c83eb12540fa41498292051c1fb412785c60c1409382d092772e8c23d8ba6836f06dc5fd847917d924e60738152926f42d423e8b06926b3f945074933a0060972071c0e3056d24ae2b0853b0e8924a66bd921f0f06484a493c53d1051248e18189ca923f1074826491b95ee0c045cc491795f20c045cd4911982a11ec5ff490b805a006c0f449079c120ffc0b04905a37e04cc1684505886214120b0c42b09b6058407281b085230a44301490189a2283247ec62d0d02113247cd26d074923b62098417017523ae6188c4291cb2a4423d8a9491bf0c0c57148d99d0e2832465c637099a13ac7aa48bd89da497a41cc12f107122de07b88a0916709d483d48ad899e28aa453c1fb23291e4621c8790913312e460f48938b5e09e48e7443388661fb2447c5c12441142e1a78cc2890b10a426f8d19090a142a445d03f1ae5221e2d88ee890fb41b48e2486d9e1e40d47c084e710da336243cc4eb1aa521b60aa8e0890c713ac4b247179b221c5a42fc0f70f5921663188d0890a70b7c42742b582260ad2427c1131f151146228801f085e10b40f0884d83b600ba421c2150d7120f614a8e9e9077075476382751a6900160028ede9073001471f4163800a058a41ac005133110e60028438905f00147cf4829800a3d0a410c0052199206e00290368f0700143c14813800a36ea403c005242120060028dea8ff3001490e47f3800a48ba11ac005046914fe002853e8fdb001470847e5800a3b823ddc0050f751f8e00292288f230014884433f800a0cfa3c3c0051b591cfe002873e8f0b001478c477b800a46e23aec00522b51d2e00291788e8b0014859472d800a455a394c005229d1c1e002914c8df700148aa46f7800a2132369c0050f211a8e0028cd0851f00141474665800a1bea331c0051ead178e0028f3c8ac3001479340bb800a02ea017c005005d146e0028f008a13001478444ad8b4e24d2247c4d7069e1774305860d0f0a368a227cf8921de435a220c29f10d9103e1d8927a87e7107469943178602344a18ac11308a10c3624587b08503486c7d584408367044c3d8415b800a04548ac40ff8d36403202ec1fb2235001602e80ff000a12a492340ff800a0174175805d0952017407f86d30cca001479c81b309da056a0d9c58b00b9056e002805d1b3a3dac49c844f1222363c07b815b126e14c47fc415b83a6001402e869908ea3e1c07f86650da6139c5e0815b0cd63ce432584ed127216342c58d23128624ec49b4143883a1d6205bc1e30b76350202ec14300ba1f9205acec51cda158476b40638c563eca030c9510f69017607f8665000a0ba4140805d08ea12540309167113203dc186870712723c442e3893e80c3) (ReplayFast.packedGroup 6 0x382201fc63d0222151c3db8fb704520bfc78f9077007e1ed4385810b03a60adc14e82c30a6618bc3d4832f0432108411383ad054a18a4315834b0b7249a4357808b0e5a07dc12d834906de065414742278e224474381826b044d1086212842117451e5608882ff043218f42a387b51e1e2b0c0858919032a0bfc83b8f1f0696074c15b81cd1c12206c216c54d174d073615286290c3e18ac2dc926901161cb40e6825b051e0ed487a41cd8ce2073210cc1110f2a18f408984df0936114c1a58cc3234a10bc2168ae70432137c22980c10ac2153c8fb8ee695cf044c24d8e1d034a2be44088499124740244918d128f2b18f457382e30476003c573811309961e5200fd17d003e0d7c383494f892e253a11dc11304752b0e5618bb695cf2b9c089863d0a8e1edc3b18931093e2bd450f8a351a5a28aa57ac62f106e3c7a573c63d09592b0e8298bcc895b349408985470f6e1dfc498849f213a258c28e834b06a601442178cc31c0600bc40384ac940f34043594a038c7a151c831862f0b4e3a1c35984d5145126b66e18dc90b2a36e24cac0c700d1206e2068e888ffb2bac4c88af6895b40240704111895a044440d89950ffa18f42a387bd077e12944d649c183c6341c49e82b106aa0d7439649ad93f627e450389ad029211e42bf915d13820a5413b8eae8ffb126c26f81131ca245f42178d650ffa158438349958222244440d42a7a4060d2c07b82a71ea524464a889108f27044c72886230f2524462db85891eba176a40dc81b095a280240dc63d0a66169479081d30a8e1edc40d84ad0c5e244415b829d0f5226544fd4911895a27ec31e881b01ee12b42a387b70ea634249018910932b1074488c5a51a1239e4689481b822212b424d811309be114c31e881a867f076c19f481b8696330c500480783b61fe2153c6290f4d08ee0c68219900e341c0f1823b0f4e45f41af872c822324442568111036e26544fd90490c7a151c3de83bf0f6e1d4c15382190ea641241538f0313fe26b486e89c0854f341c0f1881b0f4e18a41538f34903703dc08781012406206a4cad0490c7a254449fc5a7127d25466838ae682232444256863d12623c44088908115fa24fe0c68d12922312b431e8899036e41242a387b50f6e18bc4fd8a0104fe27e244cc5470f6e1d8c3bf862f0226127c4988f191ac620de9158236829326b450390f9140504462c485b7093e0d647df91af1ade23cc08891990292040c74e8ed50e7e39c448881ef106d08de299877f0f52228c20d82368933126449f81db01812086270810d0f2913a644c8c20895b06944a88f1d036e13a45f68bfb095a18f477c87b70ea619e490180f71e721db669e8af489d318f478e84e91042169c3b64821a3262faa274c9510c7a3c740db8ef90f7a0efc08588211e723cb479c86791df21edc3a98d45083a497c1a584e9132a2e5448c8ac2972b2e541808af29587079c77c87bf07c2374c39f8701240a2b0a4cac2b719f20a742bf8fb513293ce668381e3234e1e9c3148f35854a1bdc7a948219722078c8d3881b011601bc1ae8052903716ec474873f1042206c5fa8a810afe43e45f849519e3a254431e81b717da15346094f2d97260c0457849519e3a06dc4a88bef117a2ff24a8c63d1df21edc3da89511e5a2faa78ec63d1a7242741a5925d0efe1d8c4518f1c9e4f3be43db8763021a127c3d8927f069641dc78ec2e31e33304c5fe8d2d18113c5614e88289e23078c1ac823a9b6b19c426c8db4989b16c462643eb87d64522784c72d05612a1e13a8b0e839315fc60c81fd0392077c8754a6d84ee2bc2527ca871502293c53683010ed92b0e5fa8ae5158535c62bf8d709c131534704488583de22121abc3570e59265648b897b1329045e17f83031499041e08b81070e7d2ea62d38ba905fe1aca780c20b1d2930762c18c1c9c9330940ea8e4895bf160c76a40118c7a41dc78387b70c5e14cc3d4832f0a9a3c1c3db8fb70e2218f483b8f1f007e14cc2d28b910d6600446dd81d515bd2bbe78081d50a9a2bba780c54d15013bd626a8c469ddf2e746894afd8b52168c57e4ac395fa2b0c2d4876c8433344c8f285a915f9038648d8d1280233c1c3da870b0f6e1c5431e862f053e458c7b08219247a0b0c07080109ddb169c3594c8d9a0e16ec2aa86290eb92b86646886905fe2b82775c4d50d653b8618189c28ebb43543ae4edf9a0e3b768d388209daf3a1c4ed4b8185fe2752448c30313791fce2da8ae8847722443f98f530c5208ea247c47d091d00ce05f80328e531ca46928b809d9715fc83a4d6f8b1235ba69acd251a6930662bf8c1884233494108405d8a8201723b4c58b0ed1374e0158dd285ab01dc16a4ec58c5e437a400c65110013a5e31882f09d1319e47a3476d89a648922afc17d0ed90b262be855e841318c41644037841200da73fc69b23c539de15190d09cbb135c8784e5989ae402a403cd07100d1fce68387f29c7f13545b24935926a11f423d8a0a93cf279c18089c29c43273c18089f29c3739dc4f44b9190d62bbc1808b9090d70c0c17f8ade84ff14cc13f47299a4a1ca213fc41d10d609fa5cece1915f60c045ce4e1986060bfc57443f387e642b42a689f887e7151433c8303138a39241f989c29c2b281418189ce9c23153473c4bad975a0bfc5f94e09975e0bfc5fa4e0585fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e7ba805318850306007847d01520bfc33c863d00123dd45d480538a8e1edc3bf8f751986358c1a581d31176014a054c00f00123dd40858f39241a18f428585330b4a00247ba863d11d2330c790834b044d00fe2d38eea8023151c07087b70b4e0442007c0090c7a03040078011031a052480281c902a10046060800f00123dd4008803f0b4e072435984d5160626445d3403f85fe0c0c08b8ae310360734572400f81823c1c3e084270f6e1c5431e803f015216ec0f18f112002401400789ed1036254478240a9807e002431e80a902924014007414982260c3450140a9807e002478387b70c7a02a47088dc0815319e433b8229095e122c089830d0f362bd41a5908f14560ec477883db0a960e6c6e5403f82163ce40048f7501823c1c3e084270152052465886b312f200fc6dd4149815200247ba80c10b720522113c1d300a5052678387c1084e1edc38a863d0b4e072435984d5188609fc21640a980123dd4060863d01520524113423783de321a113c2ff054e206c5e6414985fe089c2c18379029215d487581db0a1204ec03642279b662f5a0e4c5a709ae1aca0a4c49515bd030631e81490b4e0304828818d19d103062d380090c7a3dd477c87b7018233a408884d517d9030631e814900123dd42d380c1149e3be43de83bf039a2b9487c81c9122d07362db84950392162448b81ef161639f20a4c1cd0182002431e8ef90f7a0efc4a88d71029107360eb80c0822318bc26b831c81c32fb42d384d51a250306004863d018233440708c1309aa246c67440e18c7a0384828818d001d038631e8f7515de3c7a060c63d0182414400780c10012370431e8ef90f6e3c7c0e98e11091608da060c0090c7a3dd406080e11a9e003a070c0c10b4a0024085863d19d241dc78f84cb0696074c37380528183002431e80a900121254544863d1df21ed478784e917320c246d78c1d1dcd014e24a810b227e43ac029862b0c3e03043fc40a99df21edc3bf8677021614cc27b8d630696074c89f90eb0c56187c24a80c100a61fe4040807d01521ac412c4053811601bc02940c186e204ec237400f8b4e33a2004c5a70222002406081cd034a003c1088219140e0384359421986063b8423c89c48423044c8ff41cd8182002431e81110a8e1edc38a81cd160224dc1818d810d66135c49d41cd801e002423a81130f62084411d8a02801f030400484750c7a04442a387b7001e07340d2821902a20a3c63142198efe089a0e6c11315ce137c83f400fa012003c4758b010eb62392007c4750c7a151c3db862f0226003c4698533106e3c82007c4750c7a003c150851c818300240e68479018218f42a387bd077e075c4a885bb03c628944d88d6121f228820e6c0c10c7a151c3de83bf03ae254478885bb03c607320ebc10b1e71030600484750c7a04442a387b70efe075c658821905160304113863d0a8e1ed478790cb142d030608980c115ce0a860e98cc68517069410cc00908ea18f410c84cb05160cbc469428b8012086433c81d708ea18f408885470f82109c085800f19860d2c93f88e520d230da0ebc229001211d408885b9054236d40d287931202075c17f8eec83af18f42a387b70efe075c113c47923c2287a0ebc63d0a8e1edc7db87b50c5e169c3ff8a0b142226bc506853319863c840eb842307620d34113828a8543002423a863d0432132c1509055065f4014661811321f50a86004821909ae19d423a863d0222151c3e084270f6e1c54085800f0a66330c790834b03a649fc800893a8433002423a863d0a8e1edc10c88d30b4a14cc79081d3126a08de31781131e2a08da10cc00908ea18f408885470f6e1dfc085800f0b4a14cc6618d1306960bfc93f921b1275003e31e84ad11d50026088832f0012003c31e85470f82109c10c8f3b1d3626e210ccf3b13a1038634d84cb120219c4697400f81c224440074151960e3b8468940e1865e086407080090c7a318c83b8e491e3d00261978219022200240a88d010c7a151c3db87150b761f0421381e320021d4c150819513d10a862dd81e30c7a151c3de83bf039b285c4d790f91ac2284a0a8c9510013003c0708009065e0864680400989961a6c6b683091ad636140a8800881c30cbc10c80e10399089e1508226865f069400742a79c122f6a0cac1e303290a3e4d7875b138509fe78f81d32001038631e85470f6a1edc31785a50d6639e413f8e1a807f19e4834400f843218f401f80e1200a24fc802863d0a8e1edc3a9800f03c639e470d8195854e3512070c03f043218f408885470f82109c07081950b4e1acc6ef8dbb1ba60a3c31e85470f6e1c5440285891a920c2486a85fd0e7e3b9c1c88700832b038408886770cf22b8418182ff0c7a151c3da8f0f20a62b8a070c10b1e7200fe10c81110c7a00fc8048011200a248c1f98d128023402431e80110ffa0382008c10b0c7a151c3db862f0a663c7c0e982b7053a00443d4841d10d61acc6dd875b0e3e2c0a01fc2190c7a00fc8028195039b370477641958b4a3844689403f8432044401f81951e660732161c4cb1dd907365758eec832b042c31e85470f82109c2d290771e3e344c6ef81d31b76065448c82b7039a0a3e8348978839b0d2c0e6403f8c7a04442a387b70ec60bfc3ca803f179a2edc5e18d671ce900fe08882ff043218f4216803f1036) (ReplayFast.packedGroup 6 0x3dd45af847d14cd052620685ad08f6299a086c009002604347ba8b5f16fe123c5c28d1b02163ce40e48ad90b6a3ba2086c00900262dfc26a801300122dac31d800900262dfc23d8ef90f6e1dfc0a48b5f05c604344b1909d170a18ac1a585b120dd0526004801316fe11ec31d8ef90f6e1d4c6a2834b091e2e142db85890ab600240098b7f091e2e140f181c9101616d456c4013829200240098151034a30c20a4c0090b4e075c31b81491a2505460a88013001220840dd8e1d0b4e3ba40e6c4d113b50546004801302a2073461881d7834a004a0e6c4cb0cea19e4317849b1c3a044c229834b034a277c45184c11dad065626b89a282a30654009800900c205440d289de82a318dc661834f02a1065600980090936137c089845306962e6c2d389ab034a05220a8cb4b05fe2ce2009c009002607342658d1f18ae05444a7810d0329073603080090292004c00481c983ae2b3a0ddcf110375004e00480131a3e315c7ba810d1c7e18ec0a887b1015611d41a590771bed054626a909682932e044eb40138b4e3ba40098009029205420ddc89113ad05464ee89df091e27620a4c0130012044c0a4848b0f362e041a58b530c6e330a0a4c009170242b444c4013802601862d38ee88027002400982ff00c22ce459f848f1681018631b84ac80272d4c5a8848f16963dd45a690ad08f63c9a004c149002600240d28d7f1c3a376a009c009002628e403080090026385431e81510a8e1edc3e08715084e1acc3f98eff062608c44e74151802600240308afb0b6a0542009c0090026042c0a484cb0dce069c64181958e5245f4691414980c200245ce81490c7a1cf42a3414980c200245ce863d15f603862da8d128027004c070814882a338543594013834a0524030800902a2290470a863d0a8e1f0421387b50e161edc38a8cc5032a423425589f3053e458c77f88ab0582235c06f89cf02b2004c74d86eb205a222a0cace150c7a06520a8c63d0292151c3e0842700c200240a88cc11649054603080090292386431e900902a2344c0d3c4d71de905468048e190c7a151c3db877f07d61acc641842b227105260048c1f00c2334400480610c7a05440a48bf309ae069470a81958a8e418c74b41498012018431e8e1d034a00fc0a441518c7a305c26a8eee8293385468940e18c7a00242a387c1084e45944f940618012018431e81490a8e1edc07087150b761f0421381e3200227ca070c1490012018431e854720c603846bf8a410b62381474b40e19e22206452080e10b6228e470286b2829301840048a0482771dfc3a984f70c221112070c49b02261262030c1a503ae03847ba800900c218f42a390630292326c62385b109ae04ea0a4c0e11eea115431e80610a8e1ed438587b70e2a08a40048149189a16c423e8bd9053e458c77f88ab19e621f40dd414989aa03847ba80090c7a052423e815082931354070800900c218f40a485dd10d20bfc5ec41499eea18f45d68ce881c3038426b81490c7a151c3db87530012069c63384790329069e26b8061001211f42dd863d0a8e1f0421387b70ea61c540f1819520022eea0a4c63d0a8e1edc3a980e1001205246338e471935052631e85470f6a3c3c2ee905318dd038631e85470f6a3c3c00480e11e22311c8298c3481c300240708c47186a31340a44151975a344a0a4cbad0e3d04ee64d8e9705fe2f42070cd2509c6043431e80610a8e1ed4787800901c211440a4813b08ea3dcc28e861d0c4618ac217833e829319e464184d510da2f4209dc86905fe2f4431e85470f6a3c3c8298bba81c316c46379053193501860d2800902763dd45f98061185618f460b847d01c104ee0048c010276069460b413b80120184615863d08f6038677c87bf07c24812030c1a50c7a00240308f7517e6305c23e854d12a2307a030c009180206940048c170c7a11ec0308ef880a7020403e825e80231bc46a0400f8afe07f2004c00f00122e6c00884910c7a18bc0d281170a8e418c0c680e08023004402981d7027618f42a387b70e2a16ec3e0842703c640043da8f0f219627d209dc95100a503860e485a711b1014e31e85470f6a3c3c3db877f0012003c5cd80e11962014c09d86b31cf247848658a4282772e6c68040e1801e069409d81c90c7a151c3db877f01c104ee004800f034a1a6c2dc8b9b0b4e39e435984cb0d1204461848002802304440088eed00a63422088c11100a619dc004800f12a23c1431e89c10a8e1ed478781e309221704861909b09ce09bc0d689690d7e04ec23682b6822f136427f81a68223014c008863d1a721dfc73c80e1a3c23702029c1a5001d00fe26889fc8023003c5cd8008801f002400780530022063401f8937200a1aca01fc113205e132c35987a520110046029800f001218f47ba80c10022151c3db8715007e07245818d81174d0046029800f00123dd4060863d002103065c8847d01531db417f88de80a7002402980a90182401477640c1858640ba054c053001e002431e85470f6e1ef43bf83bf0152030450791e1146a26d44a88d71147643e451b40c188fa39e2054c47502261e6c1a58f1119863702029c0091eea042c05480531e7218f42a387c1084e1ed438587b70efe00fc2d386b31b7607246218ba71ac63ff4455405382163ce405482ff0c7a151c3db877f0012030402991e11799)) (q (ReplayFast.packedGroup 6 0x16f42738209094a160c20a8e7e8413471c1f98208858f0c248e383f31fe60a5432290911aaa0ccc2048f290cb50b168228008856f151c3db90091a26279c1138dd08413110442e41cf9d8a0c2414a8509058e19147228f2903aa2bfa0b0c65704120adc0b082c5208a40240c68703039e002426c91c70a922b1c53f841b14d511068e384b5031a1102162d0450cae082415b830900120b148c6810f10ed0586338816088831d644e982750f250b1614a85cf0c8a4944754420984120adc07b8113208a141c1848009213e454c6c387a884134114162882900121c0c804844104110b1682282c487ef162485c42c5856e044c162869b0b6e176c20a858907ed110680d89bb08821e8246bc2751d0902b60568cfa8c8b191493748ab98e2322c73a8cb28a93402476282f30776152459780f91611074639f81d11069072e0e581fe90ef1cfc41a45db8b6e16242ed47939d8a3ca442e4645a4ee30bc93b88768acb322c1d88cb2858f298454e8acd11562a3a11fc303047e2e3474d41018202043c017424184ee09020e7c009058e45ec76281cf06be427c2b2832d063619141e3870b22621e4a163d17b100a0b1c53f45c580921712469c4dd02be3902163ca6b15822a9c54e8acb053e0d3c16345999a4a0464228835b06a6201c017428b9f6e0c74319860718b20a2c2cc48bb881a311a456c2ff1f2122ae3198c5e8c7b18f443448998b4e3b8a448c5b10b5a2afa31ec63d1a25222e2d88cac90fb275418089bc90ef09dc57f486b840e0afa42ecbf71846306c602841d08ee413241bc4d11465206e2bf915c8fff36ac2bf8d9c8eb320143ff470d83aa07122c9c28d0b72078c8e9858912d21be42ad4565977e2f9c5ee8bd51762131620e84771cb911064f184c50aca11045234565869e14cc5f18bbf179607bc2bb8e5d0b261df422b8564888318cc29b923d0e1a44c2162c0092342471c262876d1432406c31984410f42291c4f1876d0eb20a7c0f78537058a16fc52547598eb22f8a220c00915962b1c535844114fd1d665f4875921f119261008e9d239919165b08b8901f30d3c07c450b9a6646da262c4c516de19145c444c58c8e192463b430da00a2f043d680f706190f3e40d8aa687673f84623423198f632a423b8c58828742441188c7b02863162118d0910a1608c426283b318a90c3649a862f1df21edc3de8fb70d6a344c6e689f11c420c3429b83ce90173b146118a8f10162fda410c1df0ff9206e4028143153920662d685b514bd1e860048a488a9307542a48ec710ed08c656e8b2f04622c8a262c2770b7e177c3cf87a11f6e131491890f91691202e57f8b57185230145d0829f0c8e14c47ef8ec6900b239455d8aa708ee2a723ffcac1154e247c54e47fd8e7e351a3f5c359236d0e9e51e8a1908ee289a038c3a1074e0fd403842318b7e14dc11847db9bf628d23dcc34f189515368a1854d03410b1e324841d0a660b1a104c20917ed1ea63d4876d8eda28223d4d1ed05e21d543d3ca19144e255451e4795a20a0bc21d9c5af0c660c6c1d9814318ee2efc9188c7a8b9318c42e4479398ee31544f28ca4839f308c6598bdd170e073c59445dd8bba32ca0b0c9070c020582104cb61188230e462a8c5117621e4c887829f081208223c9cb6118b22c246c08bb08a93152465b853119711db617f89f68eb741f48cb81d88433196424c821908f227ea3acc37d06351bce30581c48c7b18e431e86f28a9b012c2a6473d89ae2e9a396c26f2115106e14f86430c620ccc8128d3f0812139c20d901119b11c7e2d883328e073b1400484b5196631446578b8718462ca42e384d70c8e0c0c67f46f18c62475a23dc47b13a51bae0048c2d16ae196c2e086431a1d1b9e17f831d06661c8c20490008d63363c2e18d7a8d5f0d3c7d7921a8a131424594465f985a0bfc5f3465b801230b45ab8aff05ea2e8228ecea3087e37f2284ccb518be308a1afc51d0a110d5e1af83568bfb0c2475945dd97ba0854594459591ee10e40ec454da28602440568f128a3b0c041818ba08a17316c0a18c7c8a132bb417f8afe851731641458bb089e719c44bf443d8b5a16c465a416785e6059c3dc83bb0879130e321868f09861f6a10cc2190606274a12dc5c118b5033e067825a89d347e444044ad8942113424dc6850cd5126677089f88923445c67f448b83b2065c3438fed2072085a23dc303141111be2d59112838b18c40e24453922624bc4bb84771295111e1b883a6845b08b472a44338b5a16c42da8b26885b2cd465e8be919562e3c3f88c5a884b187c315865e884704540ed81e1166d1086180868b22690fce7b789f68417082c42e43eb8f4e078c3148e5e86df3d6c219802e81fb036c07e401f8f76007a1a6c0031faa3e7480142598cb63da412c42738d3209ca1a4c2eb23e21faa19fcd0b1251082e19f820b13590cfe7418e991d410cbe0579033052e4852186c7b70ea6418c22389e705e10b0e027805105710a9e77b8e930b2a3bca150cc7109e6322a147c3b115650a2e10a8b0884ff0ba476d423b883a23fc3ac4231a4724882113c34f027507f633884dd1a41075e26b9118839313542688a28837713444e3415189a227aa0a4c8ad1421043633a900f20960eb48a84013869e2fb2004c009002627840d28009002604345c58b7f16aa16b4206814916d6) (ReplayFast.packedGroup 6 0xa8c34d852d0d0e0a4c30187c50c3e201c31585830bb618e48b684e109961a0427c876d126e19ec4a08826926f0a9449442938c721a6c27c85e901a606bc1d483ab05260cec16180b706c118e634d852d09c21a0434381410c72010c0a58f8b056606bc315861f054a0c2475f85e90b1219ec494c1f704b918e60a0814b057115a62b48f98804300840ac44fb8c7213ea48bc3c91be10f4e33c83d2895b044c48b84ac924f1a5c7854923826e37122fec2ed0bf9213e176884e81d3190c07482be923f365c829491b83c605422c0c64b0b021b6248ccd6303a6485a3d1c7a32195245e3158f7692232c5c13a8ab0920f169c80743a7926a0e9a47fc05b00f60fa480a47b186e615d22a6c4e30f62442c93f842f0a99225e3b480088e671ccc66b8df48f2b16ac3ca47a7883a1e9a2f5c6330bd50f561a78f70848f18c42da877f09120c7444b83d5048d23e617f82f288cb0754535446188ca11840e148f79fe23f4422e83ef24123632479c49501d5094e129829491bf237c5298a8304f22a9246fc8df14da300a11fc275047d23a6271845091cb18c43198a968537034c14d48df84fa2a1a46bc3fb0ba90196203806489d345cc0408855121e220446b84e9134123660408e61134123167c5804d03be0adc3a24839a4ea23e2413ca9d158e29846708aca8df7078c36a45539f16209c36a42ab85561bda083c359020e154a379c5bb23110ade31386210a760ada2b1c4eb0de50ade32a86fb056e00ba155c1ff0555097612e89328557195415541fb8c7e158a022cc1903f615fc1bc8cef008a20e437b48bb8b6e16244798fbf2332249a436c5af0b8621b2336c58b0cd921c62d7886d99d64382036d1bd00da461a42ec63124c120a63f090528fcb1f940ed8834904f193c34a90270cd604dc3d0480d89523e1a3d0c2a30f41202e27686412049059e3188166900f1a542c6866885570aac8ce42058c0208123f9c4d519491f0e31884d701f11eee2e18d108f53135426b8b028f4f18c4438406d825601b441781fb1cf51e463388790854f141c15347a19f320b5a3c9c4d717d91e26664897a8767354c1d9476983461baa3accbdf06022caa386c5b30e191cb68228ca70f591bae37580088e07063422046eb8fae1baa379c4ed14351bae32b81d30b6211c43db877f0a220d3c31b8da10a6628522e5c5cb06ee3fda34fc5a10cee1ed43e08f0f084e1a3c39683128ccf485c004465b901a1482222c34f0889195e90b8117001117fe26b89c28b2b03dc09d457986f23a322b9c4dd0b29156600c880688371a6c20d454983c63232285c7690ccd058e31581628a1315fc2b9450185fe42a2248c57f1ae509662188500803b05f400e42278cf241620e3c0e51d55045e8b581c702a2124465884710f6e18dc08b87d70f5a411407b81af200a0964137850921b60b2c11388ba8a1328ec2478a16808f011c8c44491822e45b4146869d0b7217fc8b588c51ff61eb2242cd5d202e232a0e3d0e7035e045c8b584710f7a1ad40a881c7148628d44478a40838f05441468d4d118a071c06589b713be27bc4c28daf0b0628fa220c6f31a25045e8738116885b0d3c2884117802a19643d6810b022d106e20a84d923b90ade0978f94808f011c15b44178b6a169c57d43cf8b5a0f3a083c627020e411a1e7c98708f231e21e3cb470f621e2419e890686f70dbc017862b06f611ca1abc50f22ee101c2ff432d89aa1f0a18ac57f21790c362da8a50858f054c0c18130856f07dc067415182a20adc162c2e913810ade0a889c105be00220a8c1511e3644fc174800882b718a429d853d02b5054690b815084131a6c8fd41cf9c2a345c78141518286196408b4143802a002208bc143022e002431b81cf08e21ed4385820902a221f415b82c505060a7c3288379104e341415f85bd09ce04740f584730c4e15e215bc4710f6e1dfc3eb89e7056e123c0d78ae2856f0d3c44b4151841211c43db877f0c6e16c46898151056e07346188c570d3e121215bc6371a26132c23887b50e161edc38a877f19b20a0c6d7829f104e0afc0aa85bd09ce07ac39c81bb03aa225c790834b0a5e3b648e88d8e82a305448f389bf086213fc34f848d090a3b1c80e8d8e841311c43da86371ba208248048d12839f265c0e787d71849082657c89ef18c621b44ef41cf8c6e344c0b0c5b10619045e0a1800902c20adc1048117039e0b147748c311b5e363a162c87d1b5e27c20e7c1cf1661045e31b85470f7a0efc3db81430012058415b82090c5e08c408b831d10fa388444289f0856f1ffc8224117a00a47a424681168463169c3f94209984a265c7748819039f3524822416182261eec8174143856e050c163816107e63b1425a91c7065a0f1c3d681af01ee1e9a0b0d1c707e612d4762911719fe16f481284e7039e082425284151cfe160c1a0880a8287445c15b83f302c20b148e383150f5a06bc3ff8d4901ee42441e79251085a050c1458deb04610c5615b82c5238e058484f8d4906120fcc14a86451aaa3ca43758c2e858b0584314862b06ae15643438314856f0b1c00484170f5a03dc1628637056d105e0d79004861b16d452c42c782c218ac28542c582c20b1400487ff1a922cc40d7830c858b1f5c0044161882e058441482c5208a0b1c25a91c707e6073c88b84b51d8a471c1f98491204a))) (q (q (ReplayFast.packedGroup 6 0x13c737852308fe39aa027c6ed1c3e0c1c73685970dc61b04323816b06ad001e1838e6d02d601542968e67000e39ac0688ddd009e39a41448db104aa115c2918e6e8513001c1ca8e6a809f001c7d68e6a800f14b4733800706420c1c736840b009e015428981411b620e4c6ee86d106c21b041d483630a9e195c1448482864305ac057832086af1b44399400782d602bc0038321867a39a437c8592800f10ec73385e91b620c1c7368393000e3772183c4a500a905ae0b58368844b0e546d84199870a36c20bcc3911cd900ce72980331cad05ae0a0805502d606640d48e1f0bd604842ed8db082433fc411282bb060e398a02ac10b015e1afc09080551b620e7c73840559bba01d409083f907ea0c8473280af00aa1b4405f86bb207a3f44738839d071239b47338d151cde10642f785f50be6179c72b8e7304ce0fc480a86ab02f211541ab43f9864239947348393079637721c9c1730de50da60b98ddc864304840bfc3931ce105161fc8d5a82430c847328e6b0266381c31c817f1cde0514736812108aa116c7338365880644da090c3691cce04840bd836486d30c842b443658dda387a090c1451cda39ac000800d0d7605044ca8db0801b3f447f88365001a04820bfc5eb1cd6051473683211cca05046d8862b018e05fc00088f706d10c8673583211cde0f940a28e6d0a2e04cc70384590e7a05fc70f882b095613f40a0876f1b6240f401c473d864239bc0a28e6d1cd604cc70385970dc61b0401c8647828236c2190c1410266381c7358db100721aec7f886471c3e471422a83208e673774379c0af0d7d19ee1c78e7088ff02bc1e886bf1bb90c861e18e6907fe44da003c0070513116c2f54007800e095437183631cd211fc28b8e6f162a387c09991c51c0d098e144848084af116c12ac0a50da1093e1888db1018e34ac12783211cc5093e02580af04ae38f46718255049e395c4a082631ca519e609e8e068c8f20ac25e84368c730f8c315c52d1ccd11b61e88e64872f39941c6c3971ce10356733838d1ce102be0668ddd015e11b473440af81aa39ac05783d1214e39922f5c1331c0d17a61cd8e708bb71aec3684593879237722b4ce650a5b0e0c738446d81aa0f247354439879239a221bc3c31cd107760e08e52831312f40c441a78c6216ac18d4049852a0bb474a401383ba01246dd81a722f6004c13a84710f82109c83d8592834f004c0ee80491b7609d433c81a703a6492468f83130e461c5421b41a7802607740248dbb04ea069c2c987ab02ca1c9c83d443783ba012400981a71b02164a0eec1a32009043617587f68027004c3d484391a3e132c61d8671200a077434c8d211a8647bc4bc81a711e2190c2e08dbb05d6108c6f587f7086e3edc4bd8ead021910e62658c3b0ce2077434c8d211a8647bc2b4897883bb45ec0ee8c3b200a132c33a88f11236439c8de91671a86074c0ed8105205a1e444bd41dd8ed2246c6a1401383ba004c004917a8027004c3d441dd9e364012009cc3b08da004a024c4d50f25004e6dd89790026350c2dd80491a3e07746c48d5912f507760248d1f0c8636ec4bc90050cf20774296912a83bb004c6a181e5099623c437b40498026350c265900511e20a8c32781e50092057c0ee85db10ed07962c5919083bb07740f288768093193c21c81dd00920d1c41a44398bd2162c8c88439216117a600c85db81161bca009c979002615a626588f1200a49242b481d30f11164e26a873c8ad3193c92490d7054601343f2452d89ce44bc26a86750cf217ac5f640139a3e25e46dd86430cea14b43ec87dd0efe1ad426a81a70b82228c2ef827d002514b64bc84b9034d13e63218f5e88db1ea480284cb23de18943e944519b2622ca156cfa51f2d09be271811908a1067e0cf8be283fb0ec4463419f833e30a44cd8ac703fa074c523826f165e0754657872902b6315480386331976135c62f426f83fa074c563819f18520bfc1568caf0c6216c427c87230fb241ec834826f19763ffc2dc846d19ca32943f990530dce31dc6f38b8889f30ab465785b10c62067c61482ff063a11b43f942ad948e07f40e98ac7033e30a417f899b0e52056c62a90070c6632ec13e91a1224d07f6523846d09f22b1c0cf8c2905fe32942968cbb0d4241a4391875303fa217465741fd933616ec0f18f11138207f40ad8c5519223ce41568f7a8a5b13e44cd8edd195e16c465784f9033e30a417f899b197214cc2968c55023223a41a587f30b9114b6657819f18520bfc72c44f9958e067c6148b2f116609d439184890f5632e2236c1a5148d0b466aa91ce8587000c34442939dbe164a083c589020d08863218878833f068c523411f9fa6439a07ccebd1d6a115c75d40d38c72047c07c85e919ba0ea41d5840506761a6c29684e124c6034c34384f9033a2544110920b04bd03e608f916d0d3614b427084cb0d0e13e42de86030bb616342c18ec5035e0b7c07c8b87184632bc5ee8647222903e63b68a1901f2291a08fc6390d3614b426c84e10d0e13e4149811f035e0ac415981330d36180c2b4819f20ca0b420cfc2b10bb6067c0ed8928833f0c2415882b3009a43a44858361246619ea08fc69b0a5a1a1c14986030b0618e426c84e10546067c184862b00360b0c91983a3080a047c2368133057243a433dc7331d65067e0cf8d288c57) (ReplayFast.packedGroup 6 0x18a482240078042001c4d38556800f47f40108151008230640cf800700520e142e7803a80830084037849500820e541c28043008a15d41584043804201bc020918505560802020c557062a14f415b8200805300841fb9007070a0d741cc86291abe00a4071873e805300841fb8399200e0e146af85b702a247f4040807d04be220409f9182804349b460c8021005202cc2eb4029808200a40218820804301040148043104201042db80ff008601fc04180b101661254025838507161c042fc86270c42186c3428347014e43b480f8020809712542db80ff009617e41ca87010c4e357c7c283cc8097125405980b1010601fc33e8685014e11ac7e183cc808349b460c91fd009601041aa80290ac101069368c1923fa0104936804b83c6379c2e88309028613a2020c4950052010c39f8041071615848c58071065213fc09c846a808300a424a83a106e2158201ec2e9004500ee8218eda8053052c02180238056008c014877a807318cc812402186e2118c1e68125005e070c0104035969e303487c8c0e804314f47e64001800215a400080211cd20f0c0ee8e6a801b054492840078cf6000600081391b62001c6fc8035007200340108e691cce0cc412a80971bba3ef40b680c2807300340008e67004239a40038df9007239ac09c8db1006a031c0524039801a00040108e691cce001c6fc80af027236c409e8e6d04aa377470b80d10e6e39941b1843f0902400c32b400d8002060c7338455007639b422b8e6f0082003401c803c8083399c01d8e6d08ae39bc01c85231cd600f60108e69078639941e492631bb900ee09e80008073000409e803908aa001c01e801700760b1a01ec4550002060c01d81310052008c0158b368077001c7c5403982720002006d1771cd500060038df91c0e036c0108e691cce0fa40008e6b007239941e58ddd001a36c401d8e6f030e148c0a2803d0d561cdc39d86e30d861ecc8b0400d800e37e406d80211cd20fa40208d9f029a387c736817b08b6198400686d68073381c0008e6b1cce00e46ee8225004239a41c882571cd900e670380011cd600847348e6707d2001c6fc8d2b01a205b470f817b0072395c1ca8db1006a03140bc845b00d2003435d403981a2012c36e85f68003001c6fc80db004239a4733833100b601ec05783c907863774732804b24c6338c6cf81751c3e05ec01c80c7019236c472b814d049609447368e531c7a116c00081b9049100e60bd80071bf2036c73380211cd200e436f8fdd1fae23fc0ac84b11cde061c33284071ce6099c1358e570496394a01cc17b000e37e406d80211cd2399c1f4805b22c2363422d8e6f1cda061c0a68db1006a01a412781210d7500ce1c6816f1cca0154010c02102de008473580d5004219e4010805f006639940278db100721aec7f880af1b1a08d4737405f800e37e406d8678809f0534010403b9b1a1174372873b0d5500ce1c68021809e00cc01083851cc90086019834307fa00ec70f80951cde05f40038df901ba39b433086d700d60082019c0951cde39b473380071bf200ec70f80dd0066377414483611cc9013e04a8e6f0076387c0198ddd1cda02bc6958db1009e017c0628e6b1cae0fd40ee86ad1cce028c0ba83070d8a4762051c457000e37e406886571cca10fc1318d14812b028c73283ff000e37e401d8e1f01ba39b433086d700d6309c2558159012a05ec07d8e07027236c2051c03306c2377201dc03b1cd639b40518e6f07fe12f44678e65000e37e407e8e0701b6198436b8fd11c860d5a07ec0a3031239ba051c0331bba05b40198ddd007639ac065805f9b62031c027403b815e00cc6ee83f50076023c028c01b042d00ee019816d1bb900ce7368083000e37e401d8db1017e1b4402f8e1f02ee00cc02883211cc9017e01d8db11cda028c73386d10d820d8c35e83390d763f4402f8e6f000e37e425e80510772055c7328455087e0cac35581f309020d441f884fa814700ec02f8e6f1b620d0c19e403b80760e2c01d8385033100ee01d8e65072a014201dce6d0272381c73380071bf210fc01d80db08b605ac35580a301f9017e6d880bf009f39b40038df91b6200d40bf80690d763f4402f8e651a2a013c733405f82fe36c47368e6b000e37e401a80690d763f4428b83e5214a14b4733845700be0dac19a81fa82ff001c6fc8db1006a01a435d8fd102fe39b47328d151cce07761c48e70814b029403440c38d4a387a028ce710186395c19d8db103320a5c028854f0a9608a411781dc81870cec1b4822901860a6473142979ce20a5c1cd8198852f030c14b83698a9636c214bc229015e0a5c1b4433b8bd206662368e6a818739ac2368e6b0872030c1c98e6d0bb239ac0038df900760cec737851707ca42940cc433b81860cec0cc833d81061b447a68b15095600cc70f40c3872639ac06180071bf200ec1e48e69067a43047358e6707c639b42ec8e6f0a2e42942088db10e9223dc09c8e06872739ac1e8839686d336c471e8e5712821b221b0c0af0df2020c19e842319c500ce0038df901ba1aec35e806b0d8e0564057817d1cde398c1ff86d30d4600ca1abcf4d1ccd0c8625583b8860f001c6fc80dd07de115c2af84ab07723994144cd1502d74364330404f8a5a013a02ac4371cd5013e7328e6b07863f9c73440078bd6001c732816b00aa)) (q (ReplayFast.packedGroup 6 0x3f66b18bd081f70b8407d924903a6424c5e682e10c9e201c5e98cc9179d03ee53a82e10c9e201c5e9827d062227042c5883c81c715f48ae40cf85da44fa025c04b019d0376385877c81b7036c0678a7481b712842c680d585da0b62025cbd117a617040258bcd17a62e5c13e8bd10a66169488385df03a61e7c3bf84f7069627b415791e10065012e2be804b22ba2b8c14a8b9704ea0c2475340d380122f52068c2ed0959033e5e98b3f09f22f3a025c1690b6e012c83940c58952030e1768f36817f042408d88211add02be29985c8814f09f48e740a58b1647f2051cccd124215da04fc63319fd025e2e3888523623f0204ac99b0b8e2682043c215047d02162d48ee8810316242db869b01021494042868920ca000a042c69b0b6e020429486030a4a0c7c0018324810316dc34d80810a46147c30185f901421792040c5b7010a16dc34d852b010206142fd40858d36034c2fc40818b6e1a6c29382c280ff16d417840719e0236fa006c3790ca211cc21286230c4e0dba003c00d03be001c37b84470ac100e632084ed007101be8ba80c9063101ae0f7800080d32564274405591e21e42021c5830751010636a864f21261e840998f8a8067010402182e1101a2fb42a98c4900662c0c021804105c21bec6218a9500260152027c5ab23561c8c834404396b6013c8b4804300820bac033c6490001017e2c58348809f0104086804280970e041644043809e31240208581188a017c62180331606010c025405f80662c0c0f1804f18920104925861b0b0e1b62027cb5b008200cc581805f188616ec0f191c3009d017e0098bed152a015613e85ab0c62473c5d3404f988a45a46d2404380822d6c74e916905da0002020c0431886312c02087690b622d6c5f68013009e1aca021cc4b0066246c58140419896010c5f68033160601040278013110d010e50782a320b5010648d8c428067019c02a8bed00be01041728c470066312400985c10466310c9298a950b9e35e4438404196b6311c0198c4900aa2fb400985c1021a0bac54a85cf22d2192469d88708067004c54a8033188616cc0ea80411896017c220404180aa2fb417588070c9e01040218b5a806701545f680670b0e352c5ad810d22d2080c0194067989618dc00985b51a26017e1808ba680ab440c02a8b5b174e1ae410a8c4680ab2e9c181801300aa31242d7805f1dd2312a02fc055189209e4188822900260b8414a8d511125015602a8a950606004c3bc90271886311402dc5310e19015662584511529012e5f68013174e0bfc0258c491c16069a025ca950096312c90b8b5b1b5e2e9a027c2ff174d012e9248bed16b616e431880130b621b9c5d34045988a31242e180450506312a022c04503a6439c1758b5b0c9245a4000404599923112021c64b0b6a2a548b4858d1a6e004c019904f17d900ce17782eb0065010632582028077091c3db4021804230640068007013e231401080010576001c22a807f010201cc03e80831be2371c7478ecd1c6a02fc134812b0076384c76d817b01be0fb201dc0b3004230642eb4021801a11540df80210aba0de400782bb007601fc0418ecd1d9238d41b387370dc6048c70982cf1d7d00ee0108539001a06fc0078007013e1d12010cf99001b001c00690071fe6008401d81cb240d00ee010800d200e14f47f98007007607fc4c2403b804247f40a8800d1fe6067c80386210c4e001c043803b016626842eb85c71d0100ee0068ff3200e189c310808700760fdc1ae861b0c521cfc09782db0d46003480386270076186c09781f48077008400690070a7a186c314862707ee0d742db8ff3000e08044c2804323a61a74146801500761cfc05c841306ea178c07184728077010c0038021001a401c29e8ff304022614314828d002a07c434e91d307ee16dc1ae803b0c3605448fe8041234602ec7c18191025a0742021c00700420034803853d1fe608044c292070b6e00ec31490eb12a23f1c19140418b6e0104040807d01620c3c12f91db09d1010680383f706ba1cfc30d8627024a219a01dc415091a1a6c01d402182a247f40068021200d00ee07f91d52345008642a815b137500360a891fd234200840068acb159a2984021819f0082156c3439201153a00ec1478873078229fc18087ca807705448fe800d0082156c3439201153a135c31986830aae14ec5658acd0086067c2df802114c2096455d840d0eea00ec5474041a3fa05440068acb159a010c0cf85bf0a6e0084530804106ba0d5402289bb086205445658dd309ba1cfc858874b02aa29ac17d8a7e808b0d2c5658acd14c20a3c4dd88730f321e5c21383c507ae2aec0d48d8b151d010e8fe8151001a2b2c5668041000e194418a90c91ac214e460c83550cfe00a42188ab309221d9c37f8aba801b00340038491235900a63c388c0801b00a48fe800c8053001c02185cf0051010e0108007052a42ac2ea80671d0100a67588dcf041a393a010d1fd02a2001c8c888dd1cbe16ec1a5835d06b214e40cf81ff004200a42a480ce805302148d08213049626145658acd153a42bc26b8797078a0f6c1ee83ad051e10343778aba804316ec8c89188800f47f401081510052001c020c08100fa01042dd825e808301f40408ced04562202003c021000e01041ae8355028e1fe2020c021000e051c67c403b8aae) (ReplayFast.packedGroup 6 0x3dc4aa894883bb060c03581c309d6257a035c97505d604344068649107e0ef4035889a8307060c0e1c4a90089060e4ba84d510461374338807b00f2267c0d989a5041e1d1c4c485b90f1a060c43f41b380f601d403c87430ee21dca0c1c30111c1060617f80228207046424f854c814348dc28a8f8c812b0a8c87382dd237e3e3a01dc0a10cae074c04a8103136a27fc1818275007611c2081c65703a616c426a87028143025437585b1139218dc26a848f1a26214c24c4095939616d482a8b7d1dd1014e2dc828d04b9000e21491b7205e000c1a984291b4e1a1c22480530e0d000e4298003014202541a983590852369c2438103038600bc0928d1d0a861f8a081cf75090e0f1c0c181250206466c0c08fc88307214c04a83530852369c426409586b20d2c24384290162125c1e68d1d030602542e88008830710a45cd90ec812b193404a898b12c2103c4d040a190a61f5c1844003890e214c214867f0c32188431288fd00063e747ba81830d7e0284130418381420d320b7d21b0c2205ba022c2eb008903b621a80ec808b1a64337858d035e060c92381d303e21a640228cc90cde162c1398f870c9233c40d9806b154106ce0c1924703a607c434c8045199219bc2c582731f0e19240ee87d703661f540358a96836701ac55a4183a48e074c0f88699008a33242e1866f0b1633c47c38b67035e2dec86787dd0d6a4882022d247008a1f5c0c186990cde06bc2c58c9c8307060c34c866f0b1606cc62740458fae07c429881d30d3219ac3e881f303e214c40c181dd04e606bc022841d026107ce28980130b6207120c1c1f10d3209cc6788f8716da1924035818283e31a640f8866b0c3e09cc0f987d3142507ce34c866b0c3e3db20f8c1f10d3233c4139866f0b1a31d42c58c6d0b560774335863509ae0d3c09d8deb18e507c60ee86990cde09cc20e92470b1a162c0e981f3195a222c0f841f384e607cc34c866f0b1607743ea81af193107ce0ee924703a610742d581f1869e43cc0b741dd8d3219ac30f905e839711dc76941b38d320bac335861f056603dc3ea417f83ba05fc23c81f1039606a450a81b30cae074c0bf863b1e9106ce0e581f1035205fc23c81b31421072e0bf84790366002478d8a1100120b7c0fd817f08f2002478d8a1482ff07cc00482a303ea072c61a847102fe1eda0e5c1f503e6072c00441fb8a66169491d8e5a83eb07cc0048f1b0366287a0f9c1b303e206a450f81f10352195c0e98a230b4e3cba0d9c1f303e202041e781b3123606bc10c8ee883e706940f8c1dd0cb20ecc489880503e2002444b88eb123605440f38b01007a47cc09e821c83e33c6c49a41dd82261f5c450800883a33c6c00441b3836606f678d81a3001106ce0de890103a206f40d9847503ba18ec6ed8cc30696044c77241dd9446074429986eb0cea0ad40e98e5a83a306f40e884d1143507460de81b308f213445158211141906f60d98e1d036606f463180811a01072e23887b70efe24620dec6750cae35fc0e98f2e836706f40e4801308ea06ca0dec01308ea46cc26a801305c6427464186370696330c63f4065816614fc03241b985fe0d020ccc2ed21250646692826e831318c42e641858b1615220bfc5b10efe135c1a7859520dd05f613e8144825f076c13040878b52021a020c2e1008104ae0c18a8d02fe29a40be8acd025e2ae4176812b154a205454d8d351371060e0be8acd025e2ae40868f6b158a2a940c18abf0a621f5c54d84770501060e0be90e3159905f60be8aa5025e451c55c417d937205f4546812f1eea15ac0c18a690ed22afc29087b51e1e0624558843103090626097919f157106160a881e30a421edc38a8a5f09ba1e0453e418382fa2a347ba8a9b025e15ac32c885105460b7432a90e722ce46f407b81050cb62ac43388431114a24ac3f681c30b1e173c7fa8ac903ee39820bec17d14d205fe78d89b882fb04bc15d817d08ea15ac7bf84290dd61fac55f417da46e29f20bcc4d1103d05de33882ac82df135c222416b89c6166209fc303027d056e26786da82b3150445341439a0e050a012c0250ab103c60c580f082af253c009414b8ca20dea0a3cf4d0a1105162d685f0827f16bc398413d83ce2082098c4d70d5d04be0d289b88257086c1768f230b0a2b1467e8ab9014a2afc32682bb01a22a6c0958f810fb204b63bf923e8257086c32680d11536029427384eb156210c47a88383157e0c441a785fc82470bb49224121881a0cb2083c2e10aa503fe8968b8281fb480c01940fb8b4e167206dc5b7020d03561aa889c81a70bfc19984090a0242143e784f50c2a06f45a18fce80973a6c1818ecf0e45008e0258b9701a62f540118bcd0ed2439c0e984710f6e1dfc07e402381a62f540a881e702422b8c0258b9714ea2324174802310422f4c8f98bd081a7012c5cb810d179e0bac53a880d167e0316324806a809729d418880fb01fe2f340698bd50096163406a80c5179d035653a804b04362ed42c6855d0a62036c019828108ea0352069c0fb0622196406940ff81fe04862dd891b03c62f542c585490237464402383ea81ff03fc53a831115c602a413a85b51dd22f542858033021318cc79440ff80260b8c8f340fb862203ec5ea80ff179a246c57180a90b6a3ba400982e313d903fe07d8bd508e21edc3bf921703a6)))) (q (q (q (ReplayFast.packedGroup 6 0x74c04c8715005e01e403540ad80ee1c54017800b00f2246c044409d8912002c48e815103a6026448d8864813300bc03a8079060634c2049c4af015a1c54017807700f21f3c45c40898f9e2332039c5a3063900be017806d88e2002a017c0890f6e1dfc24487531f6e01b40398093013a0264388800b0ed2459c07b90e703a646f433885b102de00bc4b3892503d20ef421582a881333edc38a807b00f2233404c889f05ba25f408f859f1d1e160c1de40ad80f601d42d8878e813b1edc38a800b015a1da404e40ad80ee01d403c82dd22ce047c6f08e2302e248b2049c00b13061da487381d311b601d403c809303b610cc43d83010489024e00589830ed2439c8de81e90b6200ba039c7b7015a024c46d800b237a246c873916703be01ca049c00b0f6e02b4244807500f246f448d90e722ce074c0ef8073012621ea039c0730ffa162407287131c5902b6005891b0ec61c54244807700f602b446d869d0b6e020401184b7118613cc3fa40ad801605440e980ad0132215a056c07500f2024e1808d3080db022403687b700161da438a8093013b227c466809980ee01e417e40938016246c3db8fb700f601e43b9800b0ed21edc244897d10ea16bc00581511096074c04c406d81121edc3bf80930b560274017c06d00e601dc03d8075237a0b7415190e722ce076c0e9896709920ef429786530c5a00bc7198def02e2058a017c65301ce0d14017409d8a8a01dc03a8079237a0b7487391670382378471188b102e23e9a049c7b70912002c04e891b21ce074c056809310e902b603a80790b5e0264122830110610276049897c813301d403c82408127002c03d80791b3211c2044c0891212002c03d807908e21edc7db877312050226044808111f6002c48184710e1e1c42044c08903a623d43fd800b1206024c3db8fb70e22054447d408991ea1fec005807300f601e4481808911f6024c3db8fb702a2246c0ef81e70b121c4c3fe8e2d1d22167c0af908f028e0ef2049c00b0a4211f40bf8f7511cd02266b187c90e2101ae3e7885a80971a5c2538122801701ac00587fb01261fa403a80790fce09d4044867500950226005806b0ff6024c3f48089100618cc3f3827506063ca42d48816811302642508088813302240058099103a1a5403587fb0fce024c3f48275060605a47c483bd0fde1b3c3fa409b8c621c7a049c0990112002c03d8079102e2074049871907821c442cf880f077a161c8ae4099801601ec03c88170ee61e642048093801601ac03b80790fea1f3c3fd409188ee1462044c00b1045006e03b80790f9d002e005801b1e3622ba00dc00b00d6243403b88ad11c1002e03581a500360b8400d800b00ee01ec03a8def011238ca00dc00b061201dc03d80751c6e05b46f9400b801601dc00d84e70126024443088b511120c0466c90791f01024604983090122006c68184e7001601dc03d807500f202640c187cf05f21c6438d860d0c86375c0b283df09763bf409f8895236a22a204cc07700f2077442d40938122006c681864f199e01cc03b807521ae041417082a32492375430085610499024600d8d0300ee01e404883091c49024603b807905ce388a044c17121ad006e00d809102e2022486b82ed061201e47454091811201d403c8de301360c22044c00b1f7101463258f3e8037002c7dc807700f238ac028807900ee38bc00d896d0b82171c7128971077a409c184401b80ee01e4143800b0ace389c03985171c5205d406681730122171400d814f022901460058401050e0334028809080170224005807500f60b5483e8df28017002c044828700ea01e466a809301320c24078864f0409026604480988017024c04e830b0016022403b80751bad02760498fa4813701d403c82e71bc1026603a80791bc5024e044807700ea024c8328dd6812719c426e91ef0126026404e808900f601d40ae809b061637ca04ec01300ee01e4011803312e216b417f87cf0c661a2a04dc67109ba47bc0d940999212080447a4093885643f2044c0890b7246d40b68ccf0d2a1b84009809303ea1d4404c88ef1186245417f86330636169c4ab40998d2a01dc03d84b709d60f7c3ef809911ce3e0420f844f1111026603b807b096e0f7c3ef876b081213ac03c87cf1f02041c441409380ee01ec03c88f5129a008c0198fb10f9d022611480930132026c04e807700f601e404480ad03e623d44a680230b5a13443e780d30e36182439541f380f601d40fa87410e8502b60fd8970811305b40f984dd015a0834484808900e601dc03c88db0f9e10243f09053128a1ce428185050175083626e807700f6103471d8e3906161d6c05c911e815b1f340568616840301dc03c88b50e121d0481a8f1b05fa22220fdc07700f601e448488db12b63d943e741f580ee01e481a81f511de1f3c46141f58ec201dc03d84b683673f9c681807700f212fc0d9890911b63d443e78945081220a20f9c07700f601e447a896d12e21dcc3cc84090f9e008a0d9c07700f601d403c87430e8240d40d988d50f9e240a005cfa5001501b603d807500f2333c0f98cd500da337a0f9cfef199d07c68f8866883bb215c32182f8830722d444190c7106105de251804480db3f140bb406b835e077403d8077030601ac0e1895f0fae24b437e83df0fbe1d943aa807305d23e04457916700da) (ReplayFast.packedGroup 6 0xf4272410d8b72041c08a410980a604343258f930212041c38e85b909ca045608887c68213014c7c981c91366014c3188f9300be16c418e879f1452014c084817d146104267c9810d180e303c4478c0c80a7014c51940938c6216c404d8f2910b23d0435b861310d501e603c809280db0424788810913820bb4036810900a6254464b406d8b5a2834084881b1382048c029805f0c660c743cf81150b162acc0cf85c30bbe09f403641158b76078c08d410980a628cc28581150246070c084866d023d0426285812300be04245798a85008218cc436819918150426285812300f2142c02f85ad02122832091c4d71419047e14a8b170256303c48890a1209e0c246aa411580a60274519405380a618dc32b81d3022a048c08f81bb1636364413b854705961edc24483d28247014c31b811f037607246c8808115f244046ed411f822a017c774411580a6017c08a86750c6e4494850411580a60454589405380a616c402f8ee900a611c43db877f0cae074c6b18dda80a7246c02f812112362f0c08f84710f82109c02991651811047e48d805f0dd62dcc5e182830e2e472408f812195f23ba208fc5911911045648d80810392017c77485b5138d01b61748c1080bf332c02f89fd145601b451986eb08e2439c3db81d30efe358c517406d93662034036810d13b607bc516405f9996045448d81e313fa017c5194115938e0c044f5408586020212029d0e703c6014a082c2dd24260c1414188ed1e61014e08f80531961040631886331582007c54e40f384b63162077cbe90b822f9a06cc51b0205035e3e5834f0776228a059c589016502de2d38c1e816746440f183eb0aaa14ec08040b18ac6287204ec2ed0131023e05880b30a1d006649981f70032023c097407f81b231b406b891b033e2a8c0f1807f03ca07fc176893d013a011c05b839b128103662d880d918ea01fc5ff80ef020e067c5dc80f185fe3652077c0d701b231d42dc863100fe2ffc5b486430012067c0778c65144246d462e887905fe2ee2077c07f20ce035c6de8a2081b32a8c03f8bff04fa036483d8bb881cf1f7435a90fe81b32a8c03f8bff0b561c9c35a90ff0b8231ca06bcb0d00fe2ffc5518e9b0e462c3403f8bff04ea035c63681d50606091a06bc0d7034a288206bcb0d01ae067c31b8725154601fc5ff88b31771035e5868a2100fe2ffc1818aa304ea3c6c5b480d70b6e26748da8c8081af2c3403f8aa318ea0a54176807f17fe09d46a885af18ca0c0c090407f838601fc63281a9144101fe3eb80d718da067c289862f1866004c23e891b161a14848318bb9060201fa06bc19f01ae123c61940d790a6225a061c9f91e36030a020c0410185034e17085851d3d030e0048bf70952034c5f885850185034e0698bf51696356454040d381a6408c06b828317ed035e0698bf11502041c03b8b4a81a716040698bef00fa00245fb40d397ee225c06b80d30da9035e23887b70efe074c6b18bf281a72fdc16f8896818f30f42e08c3e80fb0b7c014405d9b2247cc6ed400b8016092201bc00b050900a636a857f0a7200dc8ca8ec9005215749368dc700ba0fec06390a71d9a0d9c39d86c301a601f43688df081a715fc01b8ec90aba00a402e83fb018e429c76683670e6e1b8c1ae83550a7205646bb86f701b21e1a063c5391aae034a02ec5390afe00dc8ca926d1d92056401483a9020a0e9201bc57f1fce3b3402e8ed1006e0e0407340378afe00a47f38ecd00ba3b446bb86530a7215b48af803701e6251a01bc0d70afe15741c28dc7005215b400082bb1fce3b3402e8ed1018e00dc72683591daa3cdc1bc83770ba602044028713228a3a3c35681f91be23f642ed40d78afe3f9c766805d01ce3b4202ec57f0a720dfc85e8f2b1d86472c1e58df0805303942bf85390ca615c4725805d1fce00a41c3837f1e6e42f47958d5701ae472c6f288091cc22cca014c57f1da20dcc7f380ef07020e1401440ef8afe3b34073c3c31d8500a629c857f0ae235dc79b83ab06ba236401486f701de24e2072c0e51d96039a072c0e50a7205442bf8159232a3b240788ed5020a355c41c41058afe0e442a88ed1020a3b342008fa8820b15fc2ae83670e6e1b8c08282cd1d7d04162bf8d771326036437b80f380fa245a06cc2bb01b203bc0798e13044638d2078c57f004205fa072c57f00420392073c57f1c9603961bb837301ca3b440bf8ed507023b0c10b83c31d9903961c3817f1da9034e32985d30add011e14a81e30b7644fc15c81e5008d03460688f0903b61dea068c1e119b503363af86e8815b0e940a683a0814716942e380a2807b034408983d8802f005c01e40ab8b0615e204ec6950b0e07c204cc6952061024e4888c0e81133bec4f2407b869e2a4a03cd0e514aa2bca03bc1ef00eb0bb4033406d85d60434033406b99322ad40f78b7a805f226404091a0803f0b8c412811306b2257400f401b8c661aa2005c00b0f6e01b2005c06b001600bc48d801b00ea044c0e9871500f21d8c3bf807700f6000c2d888bf0a221ddc1a580ab118501d632b800a805f024c38a8079091200bc03a801b10b621244184079805e01dc03c808881271224017800b00ea01e40a881d30036216c11e883080371c5400d802e80d7002c017862f0126027426b80ad00d6054443783030b6a0c72035c0770912)) (q (ReplayFast.packedGroup 6 0x414c5c387d90e2a2f7417f806723910096016802480a729140d18c2317ba014c03a807680a7068c5ee8c23005e014c02f407798e20bfc64f8f1b09da415c5c340759e362e1c5ee80751eea3b140098077001a1374218905709ce07640aa8cd9081222641994077993e3dd46288ac1053e01d422a84eb233e08e44ce8cf70fb209c413d8763076e0ebc0ad407585fe2f72036ccbf1d89017e83d8ac104fa22cc65a8db51651014e65a8cb30e423c3c3918fb70972425432083ad0dde31c2017cc2315820bfc34d8cb3005e00340298b29096a09d474d80871086109c0e98b8700360a8c39a8c50805f308c017806d09a232cc61182ff1f6e0c74302860700be03ea036c72322c9019e611805f001a327c5228cb30bba019c44c891f18e23dd476281b880cf019c26a8c9e80cf0bfc6da8ac1196a09f44c0405f89a2019c2558c2305fe017c64f8dd910f21a4430487d90ec61594259405f8956017c2ee40678b4e32ca02fc98b00be190c3208fe3170e2004638405f801a017c15086910fb21d8c455405f98460bfc0018c511d8a133c017834080a716e4279405180fe2a843e18a90808f013c04e80471c36014c5fe8c0300a2013c600807b01860f548f0840d0efa2fec7878f931afa01fa029c0471c3601440c2804e80a33cb4023c04f008e300c02880471806013c029858100fd014e54181ef0aba0aec03a804e80a3041c5a64047808e2ff40288bfb1506013c7c9807f0d961f0c57880c300f627ea028c40d09aa011c5fe85ab0c620bcc35a90b71801011e027803d009e02746018c010b82168c061863309ae1f2c35a805100fe15f4071804711be17845fd405180e61f642e08cd2809f3014541805115e2013c5fe85b513f60b8c06184d7034a06dc43483011725013e02787ae80a318dc48d8bfd1802199c0bf8e00809f07543bf8d631801012615191bd21ce0b7404690288083273444289bc807f1a7414685b9090a00d6279800d801a01242498045007e086c60780511812013c603840d006a087c020834f1ee23032027c04f0019014600680a500930034024804f9f2600fc251804518161a5c7c48a8500ee2d3a024c03f001a141c0278bf9180e13b401e82ed0952072c020403f801a066401f40478c96417201fc03f00920034176806700a2011c11b8b72808f00341768035062200fc1848047019d0146188803f001a00d418482ed019e01245558047813a011c0f180791d29012601a8f1b00922cf401a8f1b009201445318ad503aa021c5ba4051806a3c6c01a800d00f601245ac8a6305fe18c418881950b62029c18e8b770d2a16e402f821b0b1a2dc40488b6280930c4415d800d0612014c028807900910146029800d006a16c402884d700da01ec54980c701cd01b6006803500f6075a028c00d007a01b42d8863101a6029c028834f174901460368d830b6218c405380e70b822f142de827d001a192c2c2905d00a2368c3bf879f028a008a028c00d0c96161482e852f0c2601447f481eb066e03a2073c0e71f81034e03680530c8630fc1a7809305fe2f2203dc119093a05ac217910a80db01b401a834b032201ea036c5b10a8a29cc17f8aaf10b1017e0888dbc80a700342c68035001a014c30f87d280a71b64006c00d009e00fc004404f834600d2006c035001a0694843400d801a2c645e5830100a6322c55981d50b6218c417983bb02ca325410a878d196e0f2c122400d806a003402f8bcb001a2acc0298c8b0b6218c401a84d7009e325c053916b1821013e01f8b79001a2f2c01a8053191616c431885b922d61b9c608400d806a3c6c0298c8b00da31041a7911103a62f2c2d88631006a003402783bb11f206a4608404f80a6322c2d88510801b2de40298c8b00da31041a781d30b6200343be8510801b014c6458bcb00da310464280b118c20a7c32181e103b6013c0cf89611e1e1c2c7c082c109ce047400640b1a4822792036c03512c2146a027c03515662f2c0298c8b0b6201b40e989670efa1c2c898804e80db2acc0298c8b0b6218c401a806d0efa0eec385913116f20a8c87387351822444447c406d80a6322c01a923f00bf17b46204053806a014c0f18ab31dbe1ca464b8c41222216b43198bcb014e304440d90e7033e35645bc405380be2c645e58c95042a014c64b85c10602489c5598277003e4444145859b04861e7c85d405f806a18cc1718c4080a702046428b1912c200d45e580db188232543f8804f9e362de201fcf1b006b014c0e1803500a601b44d98a2b13fa271c13a803f13b6041c14a8a310d96034c516403f936600d44e3827500da28ac2d9863100a6017c863883b1e52139c5168f93016236b4009403580da28ac029805f0212043401a81c9007e2034924884f03a6046c3188115009e1e54605403f806a072408681090c62017c51885ab022a46a401f41158b5618c45548aad081a1eea01fc109021a00d451881c900be069c1be805303862d3c87b8c0a806b0434084805309461a5c7c48115006a323c5bb8097192500d608a806d1962014c25186971f12011402f811f007e00d208ac05f1b22045208fc06d1962014c25186971f12017c13e8035039a0db46ed411b991e1f0c61f4035808a18c40d3837d235200d460541158c6204ac2378aac821b014c2c68115021a0bb4423411585d60cfa086c053021a) (ReplayFast.packedGroup 6 0x68c524403b800a2b2a01bd12b001900d6215800c805704d4491402783be204c007c02b027a242a004d0e7120a459a002c0050fae00ec48d8009000a00d40d18e20801300ec0048027007e00d431b8151001e05fc2a387b70ea6004c00288690b4208c45988b07113a1a741a580371a8a2daa007c00f037e306201acd17007e004c0308027001200fc01d8035004601045d7815103be22f40078bbc808300ec01f8023004e002400980050b6e1a747f9857b20e6404c389834b1f52010427989e712de077c00789e8808311c43da8f0f001a13ac6ae85bd1d960a9a01ac03b004e0024002803f060200d42db869d006e2b5c4de805515a500de839857b0b6e11c43da870b0c6e0a0c14f85bd057e07ac4cc4035860211c43da8f0f004e002401f803b164205440ef9053001e2c3a013c009007e004c002803b006e05440e98e9d004e16dc149869d0b121c4c02984710f6e1ef43da8fb7077e3c3c01a804100ba16a431e83010b8e403c34688851aba23441d684e7167621f48a5800c80bb004c31b805d0b6a2d1431e81ef045a41aa02ec30101c101060208ad91b5e2ba2020c4710f7a0efc3db8fb7008213cc00683b1120d00d602e8b051656223401a89cc80bb004c5cf863d06021d644f88bab00ab13cc05f40538c6e008c85a80531942021458e4053862e49f2013c0130c5e11c43db8027063a246c029802306022c7c68b8b2080a711c43de86b5077e014c9218adb00aa36bc5f24055910a2b6a029c759111e2f846298adb0fe22cb2013c91b1661002678d803b123600fc00484710f6e004c317802716620c72013ce211a2e3732004c005007e00ec2db869d02a20a8c16e91670b1200a40108d771f3205fc34481271daa416c00b8705026e04f473d84e5004e023c2454005807e00ec00285a1001205440ef807b1dd2055c03a4009807600142db891b08e21ef435a803f01522e744478ae4800b00ec48d803f000a1a1426580090b12014c774891b031a02a45ce82e309ba02fc5c8405388e2105c31b869e801300ec265891b16623ba401d800905c600ec01f891b08e21efc1f0800909ba02a457280c110c60032004c03b1236073a002c1d1007605440ef807b123600fc0298005031a05440ef891b00123ba46938973027900160ab800480a719643508b310d1219c40c681c91dd100fe01d80810c6e06f401f81af00a62cc402a81bb00ba2c6a029c1af007e06f401d80371b36002431b808100fa014c5988055839e344a029c5ff0d6236dc6bd403f923600ee029803f007606f4498806d20120482029c03f007606f403687d716f900fe01d81bd00da37440298ee9006e06f401d803f00a6015403681491482272c8f9841b14850156009806d1ba23ba2029c03b201100fe01d81bd00da3744804817f10d201b4631403b807601b40de8a40807706f40298055035e16e402a8209037a01b46e08af91dd200fc01d405580da06f451a80550b7211c43de83bf037a00dc036805f0012277c34e828d110a28fc2c182910031017e2d3806d037a204402a84710f6a3c3c4f7805f1dd204146e0405f80da47ac3ed80a10dea280202ac1bd00a7345c0368a42807f01b407880b68077169c5ec4037807600dc48d82e3132e01e428982e324d6246c7748d271176206201dc03700f2144c036803f0fae00ec001805e807f01b442280d8806f01e4289806d0026014c4db8a77152e01e423e86371df21f0421387bf07c21ed4787806d108201542ec808d10d216d40b0803f15123e3483d806f09de13c43478267006d023603c86371df21ed4787806d05fe0c04544803f14b1015603680790c6e3be43df83e10f7a1ad4289812b112244a42068965246e0c0484c88cb09ce13b45448a59157a0034550811703b619441bc84dd225610c40f0857308e611a402a88f280a701e428980131236014c5378a4d08fa4a04029807914de023433b88bd14e201e423e85210f7e0f843de86b502a2077c03d8513012204ac20689652132232c273809d14f10246419891b02a201e409e88d3017e29ea029c08d1236054403c80910cee0c044168a5108fa22f45298053025604f44698a5d017f223400640538a421efc1f087bd0d6a05440ef807b00f2144c20689652132232c2738053013b0034895800f09ba0152048c151123601e4289801301223ba4693830d027a11f4469874f0019024648d80790a26004c40c8ee8811b246c03c8513002626bc4cb89a908fa4a0203cc08d0012023400b809102a2246c0f381df02861ff409581af14ae16bc3eb801300f23ba2048c06d156a06a44db408d80da3c6c4db808d22ce03dc87387d708e21edc3a982df03be039473b81af153e004c07e408d811a3c6c03689b6811b3c6c48d8b5d011a08440408819184a3ba2046cf1b1369001600980bf06b2001203dc1e702a101e6180802280ef05548fa800c80eb132c225801280db01d43eb806c80eb0024429806d912e11c43db877f0ea601b445b816e80db3c6c32b84710f6e1dfc0e98d631429019e2d8842c80bf2ad48a38aa080a7246c52d402d805a308c0d18a44805f0aec062819e805b00b45228ac100a600341888bdd05fe00bc65a9069084e017c65f806d18a2133c21e833280bf2b045ee8311005a29140178cb504fa014c63882a124ad00b65228311193e01d46388f1b0c82))) (q (q (ReplayFast.packedGroup 6 0x39c4a8802d069e018408f806d021a013c0e981db03c2343472c80890efa0574787870b1e360364321829f01463e04160816b09ce047401b80be809f002c01c8061021a01044a8802d0a660d3c26b91e110b213143be815d009e3c3c385921700da047c06c90eb0c860a7c05182bf0d1e0a940b581eb0b7a49a40458dfe80c3002c4a8802d00820bfc06b403981ce1a6c0798d6c80170104030800b0152056c01c802d00a60204060834f03aa0192040c0391d8a002c0ad80a900c2010418e8723010e03f201cc00b00a6002c030804101260204054815b0c660ccc20480e90b120364086803905be0084027409382b618cc07e80a9063a1c8c043c8b300f9002e020800b02ae021c04985b7010203842c480131a921d7409e8e4101f6055405b8633047233d4011409380c200b40968ec5005a0104043864302ae018426b8333081203a41a7809281d3044406082f50075021e07480610c663b1409080c70122030c06985b70b120a8c3ae803b03a6021a074c15700c204a4016812d09ae03a2096c0c70122030c0ea8087007504a60ab8081002603a60748f1b013903a6020831d0e4605cc03088b301d10186020806d00aa01bc181801b0812041c03d81291e360182094cd81007503ee01f8e408167038405940898186022402340df86f215d205bcf17006502be299803a80d314c40b8805280cb02bc01d4003803e044c21484870006347442983cd00ca160c05b4003807a121c7bf800300d21f5c0ad4069807a121c7bf80a9005a05ac2988003028e2164214834b236d01960898065090e00f4214910b01521e6c1a587a5000604fc3eb815b01be01a405b40df805a1bc40b540b7890e1e2c340879b06b6214c2148379178e3472032c4870f1603ec340803d08521e6c1ad87a51a32214c1c1858f1f76493c3288129024a05b4460806480b7002c020c5a7007500c6019840d0081002e09784e109c6002c01880df025a02dc02d86330c0a01540638691131e22ca096c0c3021a18cc11080e99e36036206fc031001604bc27180910c66016a05bc031001604bc27180b700b618cc302804100aa1a444c79068816f002c09784e31dbe3b14018805b89964094306812c8063002c270812f09c6132c275810d004600cc31980310666109c067904f20d2031405b8edf026a00b2018c5b10b6a16b401680c51dbe02da005c4e1025e058c27584e102c6138c097800b0122009678d809d233e1f643b181790075002e270816302ae04bc17f800b005a3b7c08487670075002e17f84e3018613840b181570ce604bc02d80b1008e01b4061841f023e042c78d802501b20a7c3218cf7047203a4263811d02f6037c0f68535105e00c400541638302043209ac12f083e16c42708631099604b427581b9021904b6792803a80b705ac096816b099605740b185b100b60d3c378405b820e016c26f805280b70574265816f00b616c4318863f10f2409406280030269058e0ae80fb00a61f0c0b5412d899604bc27084e3025a008c048863f09d648fc3a6877c825b16c4096810d02c60bfc378412d8c7e16c4318887921a60bfc3ec812d018505ce78d808c828b0b142c781450b9e09fa0b8c41f026100d601a80fb089905be25584e482db12ac28641618956309a0afc4ab1e2500360ec800c82b306d4006414b836200320a4c1970019050e1da800c826f12f4006412f89ba003207dc4db001903ce26c800c81e310c400640e78ce20032072c4d103f9038e692851a81c3341c034401f8a16007a06dc4d3047502fe29f814a80af089c1a0400b80ae002a01cc4d3007102a60b081491c3a04ba04dc34b0de100662dc828d034606ac00c403f82be003201dc0fb01ce00ec070851a807703ec01d802d003e039a01dc03b01ca00fc07880bf04f20c0c1898723084e039c42e809b01c613448c0800c807703ec05f80e701c2036c01681470c6203cc00680a9007613340d280e281e7038407380db028e02fc05480e101ce036c0168631007613548c080e281cf039c09b80e70b42038407980b302c903ce0a180e6807700fc0788303063a1c8c459803a81cf039c26b80e7007e03c40ac86330681001600280f2805f0014017402d800a00b2080c005020103be00280ee803f001400f40ff800a03fa034c00500d105ae002819e82d300142324165800a22620b1c0050f710586002883682bb00143b6415b800a11ea0acc0050cbd055e002835e82a300141f9414d800a19120a4c005238d051e00284b4828b00149284143800a468209fc005212104de002909e826b0014841412f800a4182093c00512ed048e002894a82430014497411f800a243a08dc005187104660028b6e822f00145df4115800a31aa088c005174104360028c1a821300146174107800a26ea082c005149503f600289d281f7001452440f1800a30b2073c00518b103960028cbc81c7001465440e1800a268206cc00516ad034e0028b60819f001455d40c7800a2c22062c005164503060028afe817f001459940b7800a32aa054c00517cd02860028be8813b00145a44091800a2ec2047c00511c502360028adc810b0014504407d800a27da03dc00514fd01e60028b1080eb0014553406f800a2982036c005151d01860028a6a80bf0014513405d800a278a02ac0051539014e0028a188083001462d403f800a) (ReplayFast.packedGroup 6 0x264068004800f00144238007073e0e6c00789270c3e1f4c7598eb901960f446f64007800a003c00588470b1602640048007124e192c74e8011001a004c0008071218a0582009c0050132211c2c58011001a249c30f87d30c9600f467e88e50032224400a400d800a249c3258cfd23821874253803d0012001c07980131216488c163804d0dda00342919120802706b40ce808301a2050c05d4011800a211c2c589270c3e1f4c32586190c3a129c01e800919fa1a5c00880170e5e006c009814b01d6071c0a940138032004a00dc7d10009006626789ae802723940094017800a004404c88470b16249c67e8891000a03cc265803d11ca192c00ac7d100273f2c0284011800a003c00580990012001c493864b1d3a187c30c869700023adc03882530d120acc376851f227a03ca007c00b00120c22005c177000900267868004800f012c002c005003e001c0078009000f0594005802d0c62001c0028003002202a40ae8fcb00bd00460718004801f040c002400b800a044c24f8034801303f40038085028e02a40168631209e041a003c7d7000b002c00280070bb2004416e8009005205ac2e1800f0c6604046bc8d75018e483c36682771aa1003e003801100160b74004802902d6170c31f8005004a0544007804119fd002600580050022439c012800f03a6054401680411d8a0bc4260806700110046012805d000e00140128151001e0044016818900250046008816b0016001400385d9002a1ffc2bf82e9002e06bc15881df0ac21bdc06a8373065e250c0564011800e170c0088007001e001431f80191ab2023406983010c6621c200cc011001e0014020806f00aa0c0404f40118016068c03e400f804a02a2002c03b000e002c00290e703c600b40e98d630efe00248b380f7001e37aa002c011000e00140f1802d03a6190c810803a800b0014008c00b03460172002c0470009002600581a300a5001632180070bb200240188005000e01043ce4009800e00240088013807e1f647e040118016206c016834f0026010442f813a801f182c30681308013002c00385d90289001e01b80410036011c0038009057203dc0078055019e201406d8074801f002c00c90e7002a0ac46a4802d053a001c88b8011001e1cb2008c04102d600bc0698119011a05a43d3400f8b061ec2004c0370036011c005801900120054007801103be079c3bd4011806e006c02380070026002c00c80411d8a004403780cf00ea202c180807a802300dc00d8047001600247cd80011d8a00b40039117003200440638079011a031422f841d09da0af4030401180123e6c000802d000e00440b580ff005e3b1c4a981188023001c00585831d8a0064009804103461c4c0a8803b1d1e0854011880b022d002600380091e360e9a004c0070016459c07b8011002600640138033018a033c08a8021083a00b48df80090056110a013c0070026002c00c8041004e031c08d80211d8a202c180809080571d5c18283bb1d8e05ac02485cb0cc600aa013c00b22ce03dc0e980070026006402080db00f20084016811706020d3c0b3402180160064003916701ee009c008c0410242049c22980db0245001e0058017092a00442c480070042476a008c00b092a006404a801500221eb4822872d06e204cc03140118016006404a81a302a200b4009804103a6004401c816b0a620712008c00b003202547cd890b002a068c159810f0382004420983270336198c0a087830076085c10581068023002c00c81a3056603dc04a8015092a004405c832715a2062c0c9837902d6010c0788fe70291010e034802c8023002c00c81a305663d9c07b8095121600540a8802d092a00440a0804306f20dd4027816b042e175c3318de90d0e01a40ac4043805a004c02080430746026c0b5404f86ea11840b680e6808f06bc00540398b06037a01bc105004b068c005401b85d2002e0058025020a006c0128052803700ec01280a9008218cc2e0801b006e0574039879f21fe01ea01bc111003700ec02080250c6602a40ae807300361f2c3ec8409078200dc2e084b9212a0394349860f0c820eb427382f700ee011a01bc025015200ec0ae80730fb2170402080a70972425407286930c1e19041d684e7210a05540a480f100e9009678d80410016009401b809d014201ec13e803b01de1e8a01bc111004b016c00580410612009408480c301b201b4319829f006e00e4060814d052a108474a8155029e042c75281a10a3900e601c803f8b8200ea01ccd5902d6190c261868f0fba1ad43ec877f1036177c016820700cd00de26b80c2804b00940d28012804b0c240058041004a042c02081b91e723b12012c14d052a0b42005c03700fa002c01b807b011e0244027802d034a008c0128f1b013a02c408b80f10216019401c8125007e03d2032c0410016013c01b8091034a008c016834f1e3602c408b809d00f60a74314806502d6020426185bd0b063fa2040c1eb015501962bb80dd1e9d00e607880e724321fb40b58097007500960d2802309d6009201bc0371e36002c0278038806f002c027803700733b1402080a90372021201bc00b006e013c762802d034a00e4061810d01b2107c275829f0c86018605784c68073004c02081b8806f002c0278ec5008200e400980370372030a027c5b9016500de01d800b0072)) (q (ReplayFast.packedGroup 4 0x294249821b15162af475d812b0b56015c17f8a7880230014003800f00062adc03f803d0952263454c4003800a15741018001000e004422a8f6b17663c8c10d868500063de40c386a71d8225ac136837507060e24233816d0f0a3acc75c8e0d017a0f9c1db8e31026e499a001c00500223dac18480050aba004400984931e46029400182030002001c75d896b1d7a0e0c1c48eb31d72145c019834f00d5004e0028bb30cfa086c2498f6b0c9a1154101800100b246ec2ea88d701721d7c1ba84011d723aec75b8ebd1d2a3df423485170192099407680f1003a057c7184011800a15740088019008a410400985d50ebe101c20280f880270064008800700260d94002855d0022006400991c1008a00540758da91c623adc75e84b10292056430e849a802b004400c80151d76383422c8ebc80270014022855d04060004003896b1b5203340094011800a157400b84a9000a001c02290410baa004446b875f080e007a00bc005002e12a4002855d040600040038045019a0d944b54017800a15740038017003241040088005008a006c1c48015003f3af49328eba8037197475f40198952001200bc0050aba080c000896b0952005600280450cb9004e00080b519ce1164707401180fe2d946348d59153d003e8498004801b0c24005c1c30009) (q (ReplayFast.packedGroup 2 0xb5c0c78009061500060068005013200140078003000201fc0088007001600f42548ebb053611dc74a80c304fa314a003c005001e000c00881c3000e328c60a827d05363a52000c011001e080c00080050436124c7918f6b053601c41c781390282018c7bb4011800a003c6b48003000e299455b80111ed6) (ReplayFast.packedGroup 0 0x282ed00061b5400040038006003c7cc4003800a0004151864f05a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30182 : (runProg 6 (evenMask 217) (s30182,get4 s30182 0) p30182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h100 h102 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4082 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z4985 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5621 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2929,Z7124,Z2929,Z2929⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R Z5117 u84 84),Z1202,Z1202⟩,⟨(R (R Z2266 u12 12) u36 36),Z5818,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 Z3198 126),(R Z7632 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4454 u117 117),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1509 62),Z5268,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2429,Z6244,Z2429,Z2429⟩,Z3528⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4682,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1846 100),Z5491,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2697,(R Z6580 u31 31),Z2697,Z2697⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4114 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5024 u14 14),Z1049,Z1049⟩,⟨(R u57 Z2093 57),Z5640,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),Z7324,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4348,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R Z5159 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2284 76),(R Z5843 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3315 u127 127),(R Z7696 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4571,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u80 Z1642 80),Z5295,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2485,Z6380,Z2485,Z2485⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4716 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u100 Z1865 100),(R Z5519 u93 93),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2772,Z6680,Z2772,Z2772⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1099,(R (R Z5043 u14 14) u117 117),Z1099,Z1099⟩,⟨Z2157,Z5766,Z2157,Z2157⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7510 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4388 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5181 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2342,Z5984,Z2342,Z2342⟩,⟨Z3355,(R (R Z7740 u28 28) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4608 u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5425 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6456 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3671⟩,⟨⟨(R u65 Z843 65),(R Z4924 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R Z5559 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2827 63),(R Z6841 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4203,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5071 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,Z5794,Z2226,Z2226⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7587,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4415 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),(R Z5226 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2390 126),Z6084,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7782 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),Z4644,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1763 u102 102),Z5471,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2632,Z6520,Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u90 Z907 90),(R (R Z4962 u14 14) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),(R Z5578 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2902 u64 64),(R Z6972 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4088 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z973,(R Z4989 u14 14),Z973,Z973⟩,⟨Z2024,Z5626,Z2024,Z2024⟩,⟨(R u57 Z2936 57),(R Z7218 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨Z1207,(R Z5121 u84 84),Z1207,Z1207⟩,⟨Z2271,(R Z5824 u117 117),Z2271,Z2271⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7641 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4459,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5275,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2449,(R Z6260 u31 31),Z2449,Z2449⟩,Z3550⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1850 100),Z5501,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2704 100),(R Z6592 u31 31),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4122 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5029 u14 14),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z5645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7339,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4359,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5165 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5848 u117 117),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3321,(R Z7704 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z526 76),Z4580,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u80 Z2498 80),Z6408,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3618⟩,⟨⟨(R u80 Z800 80),(R (R Z4904 u14 14) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1869 100),(R Z5545 u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 Z2781 62),Z6708,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5052 u14 14) u117 117),Z1103,Z1103⟩,⟨Z2180,Z5771,Z2180,Z2180⟩,⟨(R u57 Z3034 57),(R (R Z7522 u28 28) u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4396 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R (R Z5187 u84 84) u117 117),Z1375,Z1375⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨Z3375,(R (R Z7752 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z588 76),Z4615,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1706,(R Z5429 u93 93),Z1706,Z1706⟩,⟨(R Z2582 u52 52),Z6476,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R Z4930 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1928 38),(R Z5563 u93 93),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2839 63),(R Z6847 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4224,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1141 7),(R Z5099 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,Z5799,Z2236,Z2236⟩,⟨(R Z3119 u122 122),(R Z7591 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4432,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5231 u93 93) u117 117),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2402,(R Z6136 u31 31),Z2402,Z2402⟩,⟨Z3443,(R Z7795 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),Z4656,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1789 u36 36),Z5476,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2646,(R (R Z6533 u28 28) u31 31),Z2646,Z2646⟩,Z3739⟩,⟨⟨(R Z913 u84 84),(R (R Z4970 u14 14) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5584 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,(R Z6982 u28 28),Z2911,Z2911⟩,(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4100 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5015 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2055 u36 36),Z5630,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2945 57),(R Z7254 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4336,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1228,(R Z5148 u84 84),Z1228,Z1228⟩,⟨(R u76 Z2275 76),Z5830,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7676 u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4554,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R Z2453 u127 127),Z6276,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3579⟩,⟨⟨(R u71 Z749 71),Z4698,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1855 100),(R Z5511 u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2723,Z6636,Z2723,Z2723⟩,Z3803⟩⟩,⟨⟨⟨Z35,(R (R Z4135 u84 84) u93 93),Z35,Z35⟩,⟨Z1080,(R Z5033 u14 14),Z1080,Z1080⟩,⟨(R u121 Z2121 121),Z5755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7353 u28 28) u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5169 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2310,(R Z5857 u117 117),Z2310,Z2310⟩,⟨Z3327,(R Z7732 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z545,Z4590,Z545,Z545⟩,⟨(R u1 Z1672 1),(R Z5307 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u80 Z804 80),(R (R Z4912 u14 14) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u38 Z1879 38),(R Z5549 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6808 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4180 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5063 u84 84),Z1114,Z1114⟩,⟨(R Z2187 u122 122),Z5777,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3058 121),Z7567,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4403 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,Z5209,Z1388,Z1388⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6048,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3386,(R (R Z7761 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z592 76),Z4630,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1736 u36 36),Z5436,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2605,(R Z6493 u28 28),Z2605,Z2605⟩,Z3707⟩,⟨⟨Z859,(R Z4934 u14 14),Z859,Z859⟩,⟨(R u38 Z1937 38),(R (R Z5568 u93 93) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6907 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4235,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1187,(R (R Z5106 u84 84) u93 93),Z1187,Z1187⟩,⟨Z2240,Z5805,Z2240,Z2240⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7595 u28 28) u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4440,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,Z5238,Z1455,Z1455⟩,⟨(R u63 Z2411 63),Z6192,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,(R Z7838 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z683,Z4663,Z683,Z683⟩,⟨(R u100 Z1793 100),Z5481,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2661,(R Z6552 u28 28),Z2661,Z2661⟩,Z3754⟩,⟨⟨Z938,(R (R Z4974 u14 14) u93 93),Z938,Z938⟩,⟨(R u7 Z1996 7),Z5612,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,(R (R Z6999 u28 28) u52 52),Z2920,Z2920⟩,(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4108 u14 14) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R Z5019 u14 14),Z1041,Z1041⟩,⟨(R Z2080 u102 102),Z5635,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2954 121),(R Z7288 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z307 7),Z4342,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1232 u87 87),(R Z5152 u84 84),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u100 Z2279 100),Z5838,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3303 126),(R Z7691 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4564,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5290,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2475 u64 64),Z6352,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3594⟩,⟨⟨(R u80 Z788 80),Z4703,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1859 100),(R Z5515 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2741 u61 61),Z6656,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1087,(R (R Z5038 u14 14) u117 117),Z1087,Z1087⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z7365 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4383 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5175 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),(R Z5864 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3341,(R (R Z7736 u28 28) u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4602,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u1 Z1678 1),(R Z5421 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R Z6444 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u1 Z817 1),(R (R Z4918 u14 14) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),(R Z5554 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2813 126),(R Z6819 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5067 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,(R Z5784 u117 117),Z2196,Z2196⟩,⟨Z3071,Z7581,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4410 u93 93),Z387,Z387⟩,⟨Z1392,(R Z5218 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2377 126),(R Z6064 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7767 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z621 u14 14),(R Z4636 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1752 100),Z5465,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2611 u122 122),Z6504,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3713⟩,⟨⟨(R Z885 u26 26),(R Z4956 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1948 38),(R (R Z5573 u93 93) u117 117),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2878,Z6926,Z2878,Z2878⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4242,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R (R Z5110 u84 84) u93 93),Z1197,Z1197⟩,⟨Z2245,(R Z5811 u117 117),Z2245,Z2245⟩,⟨(R u62 Z3193 62),(R (R Z7603 u31 31) u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4446,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5242,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2418 63),Z6212,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3515⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨(R u100 Z1799 100),Z5486,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R Z6565 u28 28),Z2665,Z2665⟩,Z3762⟩,⟨⟨Z943,(R Z4981 u14 14),Z943,Z943⟩,⟨(R u71 Z2012 71),Z5617,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2925,(R Z7097 u28 28),Z2925,Z2925⟩,(R Z4070 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4083 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4986 u14 14),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z5622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2930,(R Z7178 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5118 u84 84),Z1203,Z1203⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5819 u117 117),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3201 126),(R Z7633 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4455 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1515 62),Z5270,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2438,Z6248,Z2438,Z2438⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4683,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1847 100),Z5492,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2698 100),(R Z6584 u31 31),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4115 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5025 u14 14) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),(R Z7333 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5160 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u100 Z2285 100),Z5844,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3317,(R Z7697 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z519,(R Z4574 u117 117),Z519,Z519⟩,⟨(R u80 Z1649 80),Z5296,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2489 80),Z6392,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4722,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u100 Z1866 100),(R Z5542 u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2774 62),(R Z6684 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4166 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,(R Z5044 u14 14),Z1100,Z1100⟩,⟨Z2159,Z5768,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7512 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4391 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,(R Z5992 u28 28),Z2344,Z2344⟩,⟨Z3359,(R (R Z7746 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4610,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1698 65),(R Z5426 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),(R Z6460 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3672⟩,⟨⟨(R u65 Z845 65),(R Z4927 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1925 38),(R Z5560 u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2830 63),(R Z6842 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4214,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5094 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z5796,Z2230,Z2230⟩,⟨Z3105,(R (R Z7588 u28 28) u31 31),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1426 76),(R Z5228 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z6092,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R Z7783 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z647,Z4650,Z647,Z647⟩,⟨Z1765,Z5473,Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6524,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨(R u90 Z908 90),(R Z4964 u14 14),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1984 7),(R Z5579 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6973 u31 31),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4092 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5012 u14 14),Z976,Z976⟩,⟨Z2030,Z5627,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7247,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,Z4330,Z290,Z290⟩,⟨Z1208,(R Z5122 u84 84),Z1208,Z1208⟩,⟨(R u76 Z2272 76),Z5826,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 Z3228 63),(R (R Z7643 u28 28) u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4462,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5278,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2450 u127 127),Z6264,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),(R Z5503 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2706 100),(R (R Z6596 u31 31) u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5030 u14 14),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z5647 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z7340,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4360,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5166 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5850,Z2295,Z2295⟩,⟨Z3322,(R Z7716 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z529 76),Z4582,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u1 Z1663 1),(R Z5303 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2500 80),(R Z6412 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u100 Z1870 100),(R Z5546 u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u62 Z2783 62),(R Z6754 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4175 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5054 u14 14),Z1105,Z1105⟩,⟨(R Z2183 u122 122),Z5772,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7523 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4398 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R Z5188 u84 84) u117 117),Z1376,Z1376⟩,⟨Z2348,Z6012,Z2348,Z2348⟩,⟨Z3382,(R Z7755 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4616,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨Z2585,Z6484,Z2585,Z2585⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z4931 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1931 38),(R Z5564 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2857,Z6870,Z2857,Z2857⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4226,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1145 7),(R Z5100 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2237,Z5800,Z2237,Z2237⟩,⟨(R Z3120 u122 122),(R Z7592 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4434,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),(R Z5232 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2404 63),Z6172,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,(R Z7828 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z679 80),(R Z4658 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1790 u36 36),(R Z5477 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2649,(R (R Z6536 u28 28) u31 31),Z2649,Z2649⟩,Z3741⟩,⟨⟨Z917,(R (R Z4971 u14 14) u93 93),Z917,Z917⟩,⟨(R u7 Z1992 7),Z5608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2913,(R Z6990 u52 52),Z2913,Z2913⟩,(R Z4056 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4102 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5016 u14 14),Z1023,Z1023⟩,⟨(R u100 Z2062 100),Z5632,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2946 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4338,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5149 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u100 Z2276 100),(R Z5832 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7685 u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4556,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5286,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2454,Z6284,Z2454,Z2454⟩,Z3589⟩,⟨⟨(R u71 Z751 71),Z4699,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1856 100),(R Z5512 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2732,Z6644,Z2732,Z2732⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4136 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,(R Z5034 u14 14),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4370 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z5858 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3333,(R (R Z7733 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4594,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1674 1),(R Z5308 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z6432,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R u80 Z808 80),(R (R Z4913 u14 14) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1897,(R Z5551 u93 93),Z1897,Z1897⟩,⟨(R u62 Z2790 62),Z6814,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨Z87,(R Z4182 u84 84),Z87,Z87⟩,⟨Z1115,(R Z5064 u84 84),Z1115,Z1115⟩,⟨(R Z2188 u122 122),Z5780,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4404 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1389,Z5212,Z1389,Z1389⟩,⟨(R u62 Z2360 62),Z6052,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7763 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),Z4631,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u100 Z1740 100),Z5437,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2607 u122 122),(R Z6496 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3708⟩,⟨⟨Z864,(R Z4935 u14 14),Z864,Z864⟩,⟨(R u38 Z1939 38),(R Z5569 u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6920,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z3879⟩⟩,⟨⟨⟨Z194,Z4236,Z194,Z194⟩,⟨Z1191,(R (R Z5107 u84 84) u93 93),Z1191,Z1191⟩,⟨Z2241,(R Z5807 u117 117),Z2241,Z2241⟩,⟨(R u62 Z3190 62),(R Z7596 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4442,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z5239,Z1464,Z1464⟩,⟨(R u63 Z2413 63),(R Z6196 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3501,(R Z7840 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z689 80),Z4666,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1794 100),Z5482,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2662,(R Z6560 u28 28),Z2662,Z2662⟩,Z3756⟩,⟨⟨Z940,(R (R (R Z4975 u14 14) u93 93) u117 117),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z5613 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2921,(R Z7003 u31 31),Z2921,Z2921⟩,(R (R Z4066 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4110 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R Z5021 u14 14),Z1044,Z1044⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7289,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4343,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5154 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2281 76),(R Z5839 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3304 126),(R Z7693 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4566,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R (R Z2477 u16 16) u64 64),Z6360,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4704,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u100 Z1860 100),(R Z5516 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2743 u61 61),Z6664,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4154 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z5039 u14 14),Z1088,Z1088⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7383,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4384 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1341,(R Z5176 u84 84),Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z5866,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R (R Z7737 u28 28) u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4603,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5422 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6445,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u1 Z823 1),(R (R Z4919 u14 14) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5555 u93 93) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6829 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4199 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5068 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z5786,Z2198,Z2198⟩,⟨(R (R Z3092 u52 52) u64 64),Z7582,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4411 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5219,Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6068 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R (R Z7768 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z625,Z4639,Z625,Z625⟩,⟨(R u100 Z1753 100),Z5466,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2612 u122 122),Z6508,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3722⟩,⟨⟨(R u90 Z895 90),(R Z4958 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1949 38),(R Z5574 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2888,(R Z6957 u52 52),Z2888,Z2888⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4243,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1199,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1199,Z1199⟩,⟨Z2248,(R Z5812 u117 117),Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7604 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4447,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1472 u61 61),(R Z5243 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2420 63),Z6216,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3517⟩,⟨⟨(R u7 Z716 7),Z4675,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,Z5488,Z1805,Z1805⟩,⟨Z2693,(R Z6568 u28 28),Z2693,Z2693⟩,Z3763⟩,⟨⟨Z958,(R Z4982 u14 14),Z958,Z958⟩,⟨(R u71 Z2013 71),Z5618,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2926,Z7099,Z2926,Z2926⟩,(R Z4071 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4084 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u87 87),(R (R Z4987 u14 14) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),Z5623,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2933 57),Z7216,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z247,(R Z4316 u93 93),Z247,Z247⟩,⟨Z1205,(R Z5119 u84 84),Z1205,Z1205⟩,⟨Z2269,Z5821,Z2269,Z2269⟩,⟨(R u126 Z3202 126),(R Z7634 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4456 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1585,Z5272,Z1585,Z1585⟩,⟨Z2440,Z6252,Z2440,Z2440⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4684,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1848 100),(R Z5495 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2700 100),(R Z6588 u31 31),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5026 u14 14),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R Z5643 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2960 121),(R Z7334 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4356 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5162 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5845,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3318,(R Z7701 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z523 76),(R Z4575 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u80 Z1652 80),(R Z5299 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2493 80),Z6400,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4723,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u100 Z1867 100),(R Z5543 u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 Z2777 62),Z6688,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R Z5045 u14 14),Z1101,Z1101⟩,⟨Z2161,Z5769,Z2161,Z2161⟩,⟨(R u57 Z3032 57),(R Z7513 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5184 u84 84),Z1372,Z1372⟩,⟨Z2345,(R Z5996 u31 31),Z2345,Z2345⟩,⟨Z3372,(R Z7750 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4611,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,Z3675⟩,⟨⟨(R u65 Z847 65),(R Z4928 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1926 38),(R Z5561 u93 93),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2834 63),(R Z6844 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4215,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5097 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨Z3117,(R Z7589 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),Z4430,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5229 u93 93),Z1427,Z1427⟩,⟨(R Z2396 u102 102),Z6100,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3430,(R Z7791 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),Z4654,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1787 u36 36),Z5474,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2637 u52 52),(R Z6528 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨Z909,(R (R Z4966 u14 14) u93 93),Z909,Z909⟩,⟨(R u7 Z1986 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,Z6974,Z2908,Z2908⟩,(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5013 u14 14),Z982,Z982⟩,⟨(R u38 Z2044 38),(R Z5628 u117 117),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u57 Z2940 57),(R (R Z7248 u28 28) u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,Z4332,Z294,Z294⟩,⟨Z1223,(R Z5124 u84 84),Z1223,Z1223⟩,⟨(R u100 Z2273 100),(R Z5828 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7647 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4463,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5280,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2451 u127 127),Z6268,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),(R Z4695 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1852 100),(R Z5504 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2709 100),(R Z6600 u31 31),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1078,(R Z5031 u14 14),Z1078,Z1078⟩,⟨(R u121 Z2117 121),(R Z5648 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7341 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),(R Z5167 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2302,Z5854,Z2302,Z2302⟩,⟨Z3323,Z7717,Z3323,Z3323⟩⟩,⟨⟨Z532,Z4583,Z532,Z532⟩,⟨(R u1 Z1666 1),Z5304,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2501,(R Z6416 u31 31),Z2501,Z2501⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z4908 u14 14) u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1871,(R (R Z5547 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6796 u28 28),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4176 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5059 u84 84) u93 93),Z1108,Z1108⟩,⟨(R Z2185 u122 122),(R Z5775 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3047 121),(R (R Z7529 u28 28) u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4399 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1378,(R Z5190 u84 84),Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z6020,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R (R Z7757 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4623,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u38 Z1718 38),Z5434,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2586 u52 52),(R Z6488 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z854 65),(R Z4932 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1934 38),(R Z5566 u93 93),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6880,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4228,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1148 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨(R Z3121 u122 122),(R Z7593 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4438,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5233 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2407 63),Z6184,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3447,Z7829,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z680 80),(R Z4659 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1791,Z5478,Z1791,Z1791⟩,⟨Z2658,(R Z6544 u28 28),Z2658,Z2658⟩,Z3752⟩,⟨⟨Z919,(R (R Z4972 u14 14) u93 93),Z919,Z919⟩,⟨(R u7 Z1993 7),Z5610,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,(R (R Z6992 u28 28) u31 31),Z2914,Z2914⟩,(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z5017 u14 14) u117 117),Z1032,Z1032⟩,⟨(R u100 Z2073 100),Z5633,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2947 57),(R Z7262 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4339,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5150 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5833 u117 117),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3301 126),(R (R Z7688 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4559,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5287,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2455,(R Z6288 u52 52),Z2455,Z2455⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4700,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u100 Z1857 100),(R Z5513 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2735,(R Z6648 u52 52),Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5036 u14 14),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z5757 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R (R Z7360 u28 28) u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5172 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2318 u61 61),Z5860,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3335,(R (R Z7734 u28 28) u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z574 76),Z4596,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1675 1),Z5310,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2515 57),Z6440,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645⟩,⟨⟨Z811,(R (R Z4914 u14 14) u84 84),Z811,Z811⟩,⟨Z1908,(R Z5552 u93 93),Z1908,Z1908⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6816 u52 52),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5065 u84 84),Z1118,Z1118⟩,⟨Z2189,Z5781,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7576 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4407 u93 93) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6056,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3390,(R (R Z7764 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨(R u100 Z1741 100),(R Z5439 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2608 u122 122),(R Z6497 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3710⟩,⟨⟨Z877,(R (R Z4952 u14 14) u93 93),Z877,Z877⟩,⟨(R u38 Z1942 38),(R Z5570 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6922 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z5108 u84 84) u93 93),Z1193,Z1193⟩,⟨Z2242,Z5808,Z2242,Z2242⟩,⟨(R u62 Z3191 62),(R Z7598 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,Z4443,Z436,Z436⟩,⟨(R (R Z1469 u31 31) u61 61),Z5240,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2415 63),(R Z6200 u31 31),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,(R Z7851 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z693 80),Z4667,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1796 100),(R Z5484 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2663,(R (R Z6561 u28 28) u52 52),Z2663,Z2663⟩,Z3759⟩,⟨⟨Z941,(R (R Z4976 u14 14) u93 93),Z941,Z941⟩,⟨(R u71 Z2007 71),Z5614,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2923,(R Z7004 u31 31),Z2923,Z2923⟩,(R (R Z4067 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5022 u14 14),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z5638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7292 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4344,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5155 u84 84),Z1235,Z1235⟩,⟨(R u100 Z2282 100),Z5840,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3305 126),(R Z7694 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,Z4567,Z493,Z493⟩,⟨(R u80 Z1638 80),Z5293,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6368 u31 31),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4712 u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u100 Z1861 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2744 u61 61),(R Z6668 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1097,(R Z5040 u14 14),Z1097,Z1097⟩,⟨Z2145,(R Z5764 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4386 u93 93),Z334,Z334⟩,⟨Z1355,(R Z5178 u84 84),Z1355,Z1355⟩,⟨Z2336,(R Z5869 u117 117),Z2336,Z2336⟩,⟨Z3352,(R (R Z7738 u28 28) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4604,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5423 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨(R u1 Z828 1),(R Z4922 u14 14),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5556 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2825,(R Z6837 u52 52),Z2825,Z2825⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5069 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z5791,Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7584,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4412 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),Z5220,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2384 126),Z6076,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z7778 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z629,Z4642,Z629,Z629⟩,⟨(R u100 Z1754 100),Z5468,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,Z3725⟩,⟨⟨Z897,(R Z4959 u14 14),Z897,Z897⟩,⟨(R u38 Z1950 38),(R Z5575 u93 93),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6961 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,(R (R Z5112 u84 84) u93 93),Z1200,Z1200⟩,⟨Z2254,Z5814,Z2254,Z2254⟩,⟨(R u126 Z3195 126),(R Z7628 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4450,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5244,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2423,Z6224,Z2423,Z2423⟩,Z3519⟩,⟨⟨(R u7 Z720 7),(R Z4679 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z5489,Z1817,Z1817⟩,⟨Z2694,(R Z6572 u31 31),Z2694,Z2694⟩,Z3775⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4983 u14 14),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z5619,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2927,(R Z7119 u31 31),Z2927,Z2927⟩,(R Z4072 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4086 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z4988 u14 14),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5625,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),(R Z7217 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4318,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1206,(R Z5120 u84 84),Z1206,Z1206⟩,⟨(R u100 Z2270 100),Z5823,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3207 126),Z7635,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,Z4458,Z473,Z473⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5273 u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2448 u127 127),(R Z6256 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4686,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1849 100),Z5497,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2703,(R Z6589 u31 31),Z2703,Z2703⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4121 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5027 u14 14),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2105,Z5644,Z2105,Z2105⟩,⟨(R u121 Z2961 121),Z7338,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4358,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2287 76),(R Z5847 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3320,(R (R Z7703 u31 31) u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z525 76),Z4578,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1654 u94 94),Z5300,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2495 80),Z6404,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3617⟩,⟨⟨(R u80 Z798 80),Z4724,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1868 100),(R Z5544 u93 93),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6704 u52 52),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R Z5049 u14 14),Z1102,Z1102⟩,⟨Z2162,(R Z5770 u117 117),Z2162,Z2162⟩,⟨(R u57 Z3033 57),(R Z7520 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4394 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5185 u84 84),Z1373,Z1373⟩,⟨Z2346,Z6004,Z2346,Z2346⟩,⟨Z3373,(R Z7751 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z586 76),Z4614,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1704 65),(R Z5428 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u52 52),Z6472,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3677⟩,⟨⟨(R u65 Z849 65),(R Z4929 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1927 38),(R (R Z5562 u93 93) u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2836 63),(R (R Z6846 u28 28) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4216,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,(R Z5798 u117 117),Z2233,Z2233⟩,⟨(R Z3118 u122 122),(R Z7590 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),(R Z5230 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3441,(R (R Z7792 u31 31) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),Z4655,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1788 u36 36),Z5475,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6532,Z2645,Z2645⟩,Z3738⟩,⟨⟨(R u90 Z910 90),(R (R Z4969 u14 14) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2910,(R Z6980 u52 52),Z2910,Z2910⟩,(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4099 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5014 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z2046 38),Z5629,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2941 57),(R Z7250 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4334,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1224,(R Z5125 u84 84),Z1224,Z1224⟩,⟨Z2274,Z5829,Z2274,Z2274⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4464,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5282,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6272,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3575⟩,⟨⟨(R u71 Z748 71),(R Z4696 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1854 100),Z5506,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2714 u84 84),Z6632,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4134 u84 84) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5032 u14 14) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z5650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7342,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R (R Z5168 u84 84) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2304,Z5855,Z2304,Z2304⟩,⟨Z3326,(R Z7728 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z535,Z4584,Z535,Z535⟩,⟨(R u1 Z1668 1),Z5305,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6424,Z2507,Z2507⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4911 u14 14) u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u38 Z1873 38),(R Z5548 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 Z2787 62),(R Z6804 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4178 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5060 u84 84),Z1112,Z1112⟩,⟨(R Z2186 u122 122),Z5776,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3048 121),(R Z7566 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4400 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5208 u93 93),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z6040,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4624,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u38 Z1729 38),Z5435,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2602,Z6492,Z2602,Z2602⟩,Z3706⟩,⟨⟨(R u65 Z856 65),(R (R Z4933 u14 14) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1936 38),(R Z5567 u93 93),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6883 u52 52),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3877⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4231,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1182,(R (R Z5105 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2239,(R Z5803 u117 117),Z2239,Z2239⟩,⟨(R Z3123 u122 122),(R Z7594 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4439,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z5237,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2409 63),Z6188,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3488,(R Z7832 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z682 80),Z4662,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u100 Z1792 100),Z5479,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2660,(R Z6548 u28 28),Z2660,Z2660⟩,Z3753⟩,⟨⟨Z926,(R (R Z4973 u14 14) u93 93),Z926,Z926⟩,⟨(R u7 Z1995 7),Z5611,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2916,(R Z6995 u28 28),Z2916,Z2916⟩,(R Z4063 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4107 u14 14) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z5018 u14 14),Z1038,Z1038⟩,⟨(R u100 Z2075 100),(R Z5634 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7277,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4340,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5151 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2278 76),Z5835,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3302 126),(R Z7690 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z5289,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2459,Z6292,Z2459,Z2459⟩,Z3593⟩,⟨⟨(R u80 Z787 80),Z4702,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1858 100),(R Z5514 u93 93),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2740 u61 61),Z6652,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1084,(R Z5037 u14 14),Z1084,Z1084⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7364 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4382 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5173 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),(R Z5863 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3339,(R (R Z7735 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z576 76),Z4598,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1677 1),(R Z5418 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2518 57),(R Z6441 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R u1 Z814 1),(R (R Z4915 u14 14) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z5553 u93 93),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u126 Z2809 126),Z6817,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4195,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5066 u84 84),Z1121,Z1121⟩,⟨Z2194,(R Z5783 u117 117),Z2194,Z2194⟩,⟨(R Z3069 u127 127),(R Z7578 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4408 u93 93) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z5215,Z1391,Z1391⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6060,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3412,(R Z7765 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z615,(R Z4635 u117 117),Z615,Z615⟩,⟨Z1746,Z5441,Z1746,Z1746⟩,⟨(R Z2610 u122 122),(R Z6500 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3712⟩,⟨⟨Z880,(R Z4953 u14 14),Z880,Z880⟩,⟨(R u38 Z1945 38),(R Z5572 u93 93),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6923 u31 31),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1195,(R (R Z5109 u84 84) u93 93),Z1195,Z1195⟩,⟨Z2243,Z5809,Z2243,Z2243⟩,⟨(R u62 Z3192 62),(R Z7601 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z440,Z4444,Z440,Z440⟩,⟨(R (R Z1470 u31 31) u61 61),Z5241,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),Z6208,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3512,(R Z7852 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u94 94),Z4668,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1797 100),Z5485,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2664,(R (R Z6564 u28 28) u52 52),Z2664,Z2664⟩,Z3760⟩,⟨⟨Z942,(R (R Z4977 u14 14) u93 93),Z942,Z942⟩,⟨(R u71 Z2010 71),Z5615,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2924,Z7042,Z2924,Z2924⟩,(R (R Z4068 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4112 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R Z5023 u14 14),Z1047,Z1047⟩,⟨(R u57 Z2089 57),(R Z5639 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4347,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1248 57),(R Z5158 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5841,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3306 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4570,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u80 Z1640 80),(R Z5294 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2484 80),Z6376,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3613⟩,⟨⟨(R u80 Z794 80),(R Z4715 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1863 100),(R Z5518 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2745 u61 61),Z6672,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4163 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R Z5042 u14 14),Z1098,Z1098⟩,⟨Z2151,Z5765,Z2151,Z2151⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7499 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5180 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2339,(R Z5918 u31 31),Z2339,Z2339⟩,⟨Z3353,(R (R (R Z7739 u28 28) u31 31) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),(R Z4606 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1694 65),(R Z5424 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R u65 Z840 65),(R (R Z4923 u14 14) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5557 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2826,(R (R Z6839 u28 28) u31 31),Z2826,Z2826⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4202,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5070 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,(R Z5792 u117 117),Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7586 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4414 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5225 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,(R Z7779 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z632,Z4643,Z632,Z632⟩,⟨Z1758,(R Z5469 u117 117),Z1758,Z1758⟩,⟨Z2630,Z6516,Z2630,Z2630⟩,Z3729⟩,⟨⟨(R u90 Z899 90),(R Z4960 u14 14),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1977,(R (R Z5577 u93 93) u117 117),Z1977,Z1977⟩,⟨(R (R Z2900 u52 52) u64 64),Z6963,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4247,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1201,(R (R Z5113 u84 84) u93 93),Z1201,Z1201⟩,⟨(R (R Z2264 u12 12) u36 36),Z5817,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u126 Z3197 126),Z7629,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z4451,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨(R u62 Z1504 62),Z5245,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2428,(R Z6228 u52 52),Z2428,Z2428⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R Z4680 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),(R Z5490 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2695 100),(R Z6576 u31 31),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3776⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4984 u14 14),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),Z5620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2928,Z7121,Z2928,Z2928⟩,(R Z4081 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30182 ok30182)
