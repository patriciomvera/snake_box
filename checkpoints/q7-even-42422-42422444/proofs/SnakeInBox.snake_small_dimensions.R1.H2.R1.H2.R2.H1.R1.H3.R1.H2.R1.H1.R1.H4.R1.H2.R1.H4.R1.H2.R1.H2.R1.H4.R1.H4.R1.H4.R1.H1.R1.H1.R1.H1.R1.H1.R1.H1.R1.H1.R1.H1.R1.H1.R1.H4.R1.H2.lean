import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 8560226081394077073430) (lf 90117)) (node (lf 11208532131) (lf 1116987273641295896) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 102261695397940) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 8559919828922833928200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 7305766428382346068006) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 1117015860944044056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 1026922976736215098) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8191147077034557440008) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 94567060275244) (lf 999917876880851032) (lf 3288473609)) (node (lf 3959857203) (lf 8412724189696705167388) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 13690912844) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753999085758) (lf 7305676342096147333132) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 48929945329673) (lf 116557561544788) (lf 48929945329673) (lf 48929945329673)) (node (lf 5570601027) (lf 125351439925288) (lf 5570601027) (lf 5570601027)) (node (lf 15101321433) (lf 125359358771296) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3490139) (lf 1044936278955327514) (lf 1597573)) (node (lf 55528894341157) (lf 1008908577555300376) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 1008918473160097844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500738601) (lf 6124994647185017716744) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1400971) (lf 112159246352408) (lf 8560081977201117233194) (lf 1400971)) (node (lf 130303739125901) (lf 10469310492) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322190992) (lf 1116998268757917760) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 7453367386077380771848) (lf 958517) (lf 958517))) (node (node (lf 5570207763) (lf 116557292929076) (lf 8560262135479863541828) (lf 5570207763)) (node (lf 16644571321) (lf 11543085096) (lf 16644571321) (lf 16644571321)) (node (lf 103972048137830297584173080) (lf 136353133035596) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3260675) (lf 7674737324360576057356) (lf 3260675) (lf 3260675))) (node (node (lf 711654513434574986) (lf 1138778) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412128323) (lf 8412553061706957799468) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181459523) (lf 1103490769484300296) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 6272586621870053474326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 7969786163542802956324) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 125351037042712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 704564) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261609002) (lf 7231817306008113594376) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 85771235426332) (lf 7305766433879904206896) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1035913683047710748) (lf 4228243499) (lf 4228243499)) (node (lf 51132995624981) (lf 1008922871206674504) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872496543863466164312) (lf 8560262102494514708488) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004465171) (lf 1008911878707740736) (lf 8191327260602071187536) (lf 29139004465171)) (node (lf 104466155389082) (lf 1116994970222805032) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584825608357357895706) (lf 14227947604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 136348770959466) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 112161729380396) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474425541) (lf 792723702625468452) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 7305658333195195957270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 8191327236412815376420) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 1117009263874179096) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 136347495776308) (lf 5302214727) (lf 5302214727)) (node (lf 1648378493627121710) (lf 7305658325498614562824) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1433745) (lf 9060286504) (lf 936856486981271620) (lf 1433745)) (node (lf 35737416605737) (lf 918820091930968092) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 1035951066443415624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007707) (lf 8559955859918876213260) (lf 1007707) (lf 1007707))) (node (node (lf 954848892909928580) (lf 136348502523976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 116555346772008) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001951) (lf 126450951569494) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 7969759133148945661972) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 105557411561496) (lf 12953297041) (lf 12953297041)) (node (lf 113263053914246) (lf 94565114265644) (lf 113263053914246) (lf 113263053914246)) (node (lf 65428391780423) (lf 972891876573773904) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457353) (lf 972878684648833046) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286727) (lf 3359063) (lf 828752501724708890) (lf 286727)) (node (lf 11476983971) (lf 116553870114840) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1116998268757737524) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 6272559592575707807752) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 79174032212100) (lf 112159246352395) (lf 7453376409769309945894) (lf 79174032212100)) (node (lf 24741897609229) (lf 15435874328) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 105558888218688) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007251) (lf 891813890416492552) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 94567060389932) (lf 1071984267011932264) (lf 1187981)) (node (lf 12550824083) (lf 10469851164) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 112157300310092) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105593) (lf 828759097855049740) (lf 2105593) (lf 2105593))) (node (node (lf 1261056275853262856) (lf 1117009265149542484) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13624713411) (lf 868392) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 136354475212896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 7969885233938512265236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3440993) (lf 6494001601647080685604) (lf 1597575)) (node (lf 125905692565637) (lf 105557948629016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 116554004594740) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 7010438362724686807048) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42334217805837) (lf 116557561364504) (lf 1044936280029069354) (lf 42334217805837)) (node (lf 130303739076749) (lf 7822194192156302082076) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 123158187999296) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 9328869428) (lf 8560199086184591867974) (lf 10134659219)) (node (lf 16644571321) (lf 112155286732840) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 1117009263874195540) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326211) (lf 7969930265536739541004) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 123154631311456) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 105564659515436) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 8191048005539336503318) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3539307) (lf 936849888569327652) (lf 2483200005)) (node (lf 126455045701766) (lf 954875276826345496) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 126450683035700) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 6272631650169745866760) (lf 7315742797) (lf 7315742797))) (node (node (lf 139271) (lf 837755301926486044) (lf 7674737344151785357360) (lf 139271)) (node (lf 7449600047) (lf 7527109337371195686940) (lf 7449600047) (lf 7449600047)) (node (lf 51132995510293) (lf 1117009263874179144) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 6051198665889813790732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801155093) (lf 9060433992) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592315) (lf 125351037042728) (lf 4362592315) (lf 4362592315)) (node (lf 6241869901) (lf 126450683035734) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 85765396856856) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 954857686116761644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 1103490771497566246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 6494019608349008805910) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3449251) (lf 7674638259462424887334) (lf 319495)) (node (lf 58826892337187) (lf 7114244120) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 102260621770810) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 6494019600652427411464) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 9060401192) (lf 909835988728627270) (lf 1695883)) (node (lf 11215908654132681310224) (lf 112160655638556) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775720983) (lf 15301640264) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 6493929530858903093260) (lf 893021) (lf 893021))) (node (node (lf 47830836387863) (lf 112159514869836) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691389105) (lf 125351037157416) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913148743045081579550) (lf 16643981398) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326231) (lf 8560081965106489327636) (lf 3326231) (lf 3326231))) (node (node (lf 105563720745104) (lf 7113867288) (lf 105563720745104) (lf 105563720745104)) (node (lf 1035941177349128326) (lf 8486511174787770613804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 5460866824533992112136) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260747) (lf 7969849206241004863510) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 7305658335394219212826) (lf 286739)) (node (lf 15235113123) (lf 125351036878872) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 6040387636) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841))) (node (node (lf 9664798852) (lf 9060024344) (lf 7969930279830390702118) (lf 9664798852)) (node (lf 11068532859376786292772) (lf 774704900767809564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 918839882871832640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1026915282100977708) (lf 7674737355146901635140) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 864785690750451752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865737) (lf 1008918473831350348) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 8560081960708442816524) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 123154631229526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 954857684640104492) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564909264) (lf 136354743648356) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 7969930269934786052116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3391845) (lf 7969741127546529169444) (lf 1335443)) (node (lf 125355399856260) (lf 1035933474257109016) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 1035944469373550644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 7674521149379438624776) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000834017453136196747268) (lf 9328869400) (lf 8560181056392919564330) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 94568469331996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586627) (lf 136352327729216) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 8191246156226359771144) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 136348770959412) (lf 8781587036667273412678) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 123151745187880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16644833497) (lf 14227816532) (lf 16644833497) (lf 16644833497)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567))) (node (node (lf 10537361557) (lf 1117015862219309152) (lf 10537361557) (lf 10537361557)) (node (lf 97926681115943860034904068) (lf 94565114118188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139264581) (lf 1103490770289606676) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408183) (lf 6493992586751244533782) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 7969849213937586257956) (lf 11074084997)) (node (lf 22542605918217) (lf 13690830872) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 1026943867054456884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 7305649318299359805448) (lf 7315497005) (lf 7315497005))) (node (node (lf 385031) (lf 85770967367708) (lf 7969930285327948841008) (lf 385031)) (node (lf 16040468655) (lf 105563585773596) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 126450683002952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956185273) (lf 828743704692031500) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 125353386082376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11732417495893935505438) (lf 954875276826345512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321693) (lf 1026943867054456918) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 85767678558232) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1008900880974135340) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 114361558327376) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 828759098526138390) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3187075) (lf 882806693175001126) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 125351037190168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 918836584605384762) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 7969759126551875895304) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 9329000488) (lf 1044943977549987910) (lf 1433759)) (node (lf 864788446912544912) (lf 8486457122796149047324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 136347495776328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181868268) (lf 828747003226963980) (lf 17181868268) (lf 17181868268))) (node (node (lf 84023517438318590189256710) (lf 112159515033676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526449) (lf 123151745499176) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1117015860944044122) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 936849887495585812) (lf 3195163) (lf 3195163))) (node (node (lf 123158188507280) (lf 864785690750451736) (lf 123158188507280) (lf 123158188507280)) (node (lf 40136939708425) (lf 1026915280154820652) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 6272523563778688778248) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 7969876227838769135638) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 882806692369694746) (lf 1106053)) (node (lf 55528894275619) (lf 102259413696536) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 589876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 8191020976244990836744) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 352267) (lf 9060122648) (lf 8560262118987189125158) (lf 352267)) (node (lf 97318390292621) (lf 954848888546983964) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 116561118134336) (lf 123709085556881) (lf 123709085556881)) (node (lf 1108019663920054450) (lf 7674701293364533772296) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 7969930296323065118788) (lf 14027202705)) (node (lf 1396180759832051750) (lf 94563771711528) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 53332287234073) (lf 125358016593996) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 972878683977744396) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 136348502523990) (lf 102815008792731) (lf 102815008792731)) (node (lf 8338874188302428700867) (lf 94565113954348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 1103463281693196296) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 8560262109091584475156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539301) (lf 7969759141945038684196) (lf 1089541)) (node (lf 2751782947) (lf 116553870278680) (lf 2751782947) (lf 2751782947)) (node (lf 114912724082885) (lf 6040502324) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084363) (lf 8781325793804024987656) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112710479093893) (lf 126453166161944) (lf 936849889374634032) (lf 112710479093893)) (node (lf 3288719399) (lf 85767678754844) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1008918473160097864) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 7969930263337716285448) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1008908580441292858) (lf 8560289158177139441734) (lf 14161240211)) (node (lf 105015911276699) (lf 102259413696552) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7231799298206673846292) (lf 3260681) (lf 3260681))) (node (node (lf 86321998758028) (lf 15435874315) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 918828888023990316) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678058756990325784612) (lf 1103490770423824406) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 7969732112650693017622) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 57727112241161) (lf 1026937269984591896) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 125351439925300) (lf 5436465227) (lf 5436465227)) (node (lf 130307430383788) (lf 6272640657369000624136) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81605370723245044590002182) (lf 85771235967004) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 85767947354140) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 123151745499208) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812229816) (lf 7453151215494289850380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 1105992) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325103) (lf 1026932871938015272) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 1117015860944044118) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7969741118750436147220) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 10469212184) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 11543429164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 1103500669115629636) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 882806692101259286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 972878685722574886) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 1026943867054456856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 116560715481146) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 7305703361494888349704) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 1138728) (lf 1044946176573243466) (lf 1187857)) (node (lf 105564995960976) (lf 1026906483659030556) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106603593) (lf 8486457149184428113996) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577847487) (lf 828753600296828940) (lf 16577847487) (lf 16577847487))) (node (node (lf 10604437638) (lf 116557561380948) (lf 10604437638) (lf 10604437638)) (node (lf 1153027620231119024) (lf 1026943867054456872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 868442) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326235) (lf 7305766418486741418004) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 1008900880973791256) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 1116987273641803820) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608413863) (lf 7231754255613330292744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 7969885235038023893014) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 8560262110191096102934) (lf 155653)) (node (lf 11476967587) (lf 102258474123288) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 12482723892) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 7305793449980110340134) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 125351439925272) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 125356808634426) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 8560081958509419560968) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 94567328710700) (lf 1044953873154637912) (lf 5435957257)) (node (lf 3557187603) (lf 123155772080156) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 1117004865827684428) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753998954686) (lf 7453250294686092181516) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1261021641035644936) (lf 14228185172) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5033746499) (lf 15301640232) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 126458870415456) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3318163) (lf 8191210137324945391642) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 102261695397912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113263389532298) (lf 112157300195380) (lf 113263389532298) (lf 113263389532298)) (node (lf 57731139051561) (lf 6272568599774962565128) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1663115) (lf 112159514787864) (lf 909828291207708714) (lf 1663115)) (node (lf 97318390243469) (lf 1116978477548240924) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 1008911876090445888) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 7674728314962298044424) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 116557561364532) (lf 7674755370644922777670) (lf 1812127763)) (node (lf 16644571321) (lf 1116987273641295912) (lf 16644571321) (lf 16644571321)) (node (lf 103972048106303450790821912) (lf 1008922871206690900) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3285391) (lf 7969885229540465754124) (lf 3285391) (lf 3285391))) (node (node (lf 837756402579759242) (lf 1026943869403299936) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734412161093) (lf 837764095804915756) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 1103496267042521096) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 828747003898052630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 127005338427555) (lf 7114129432) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871693) (lf 136347495612468) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288167125515646877738) (lf 7674539163777948139528) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980976582794) (lf 774704907143184412) (lf 7305793455477668479024) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 10469408796) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076869) (lf 1026937269984591944) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583272) (lf 8560289124092278980616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 116557292929096) (lf 8560262142076933308496) (lf 46732801122323)) (node (lf 102816283967642) (lf 12885426216) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584816600607743361050) (lf 1117009263874359380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 9150503889449974857772) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497681093) (lf 101166210785318) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408193) (lf 7674593214670058078230) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3375481) (lf 828755801064947750) (lf 1105927)) (node (lf 10920940892388331929636) (lf 6040502296) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 16643981364) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493358686254) (lf 7674593206973476683784) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 9328721960) (lf 972885284000301124) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 8412634117704157593628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 123152416637000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007675) (lf 8781316788803793485836) (lf 1007675) (lf 1007675))) (node (node (lf 116558702747780) (lf 136347495497739) (lf 116558702747780) (lf 116558702747780)) (node (lf 21475369022) (lf 14227767336) (lf 21475369022) (lf 21475369022)) (node (lf 52232909938767) (lf 15435874390) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 828759098391920660) (lf 3227927) (lf 3227927))) (node (node (lf 15100780689) (lf 4832165912) (lf 15100780689) (lf 15100780689)) (node (lf 1035941177349128326) (lf 11543461932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 1103500669920936016) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 1044936278686892054) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 7305649328194964455450) (lf 548871)) (node (lf 12013854883) (lf 5771788312) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 112155286896692) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076843046387410583718) (lf 6493920521460625080328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 79174032212100) (lf 9060401163) (lf 7674737338654227218470) (lf 79174032212100)) (node (lf 59926403964941) (lf 868376) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 1008911876090298432) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 909828288926007304) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 94567328825388) (lf 7674737351848366751806) (lf 11879456909)) (node (lf 102266595197074) (lf 136349911810076) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287332425) (lf 13690945612) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105569) (lf 7305703363693911605260) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 9060434006) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 16643981352) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 126459138850916) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3490145) (lf 828753601907441700) (lf 1204363)) (node (lf 94569074278532) (lf 918839882200645656) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 116554273030196) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 7231799291609604079624) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 9060401176) (lf 7305793452179133595690) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 774704903854850076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 9150593972437638709312) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 126452897726516) (lf 7969930297422576746566) (lf 10403094675)) (node (lf 1531963) (lf 116553870114856) (lf 1531963) (lf 1531963)) (node (lf 15034163412) (lf 1008922871206723668) (lf 15034163412) (lf 15034163412)) (node (lf 3350935) (lf 8191327223218675843084) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 94563771940908) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 666609718919331852) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 8559982887014198624278) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 972878685588357156) (lf 4630683653)) (node (lf 126455515504774) (lf 112155958018072) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886822541) (lf 7114276916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 6493992579054663139336) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 85771235688476) (lf 7969885249331675054128) (lf 253969)) (node (lf 11879702699) (lf 837755298638151708) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 6040502344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775456441) (lf 6124985642184786214924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 123151745351687) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592287) (lf 7114129448) (lf 4362592287) (lf 4362592287)) (node (lf 6241869853) (lf 7114276950) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7674584206371291693076) (lf 3162383) (lf 3162383))) (node (node (lf 1302679) (lf 85766739034136) (lf 1302679) (lf 1302679)) (node (lf 1026937276964839556) (lf 116559775957036) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307497435301) (lf 134703329247300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3547567) (lf 828755799991205910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3473785) (lf 7969786164642314584102) (lf 581639)) (node (lf 58827831877675) (lf 704536) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1008908577555415098) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 828755799051681800) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 123154362794024) (lf 936857586492899398) (lf 1302663)) (node (lf 11215908654132547092496) (lf 9150503880653881835548) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106488855) (lf 1117018059967332424) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711434936395595868) (lf 7305586270103599759372) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5838675991) (lf 112159514902604) (lf 5838675991) (lf 5838675991)) (node (lf 12953575609) (lf 126450683002920) (lf 12953575609) (lf 12953575609)) (node (lf 15101321423) (lf 1026943867054456922) (lf 15101321423) (lf 15101321423)) (node (lf 3408153) (lf 882806691967041556) (lf 3408153) (lf 3408153))) (node (node (lf 123155906789520) (lf 327704) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535120453701) (lf 1008900881645305900) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 5534653800828964536328) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 8191210135125922136086) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 7969741122048971030554) (lf 548883)) (node (lf 8338730055520019054755) (lf 126450682724376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485861384) (lf 123151745351732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755045) (lf 7305577260705321746440) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 9328459800) (lf 8191291208715307974694) (lf 1138699)) (node (lf 11068532857727317475340) (lf 85765396955164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 918839883140268096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 1044936277747367944) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 94567328989228) (lf 7969885260326791331908) (lf 14026940553)) (node (lf 1387172460461588500) (lf 94562832187432) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972287513) (lf 123158993305676) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 882806691430170636) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 125353386082390) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 94563771777068) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1117019159479009382) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3424613) (lf 8560036937906308562980) (lf 1597587)) (node (lf 1026915284114751620) (lf 105560230330392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 116555346772020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080093924) (lf 7969669054559328321544) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293082253) (lf 123154362794008) (lf 882806693846089776) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 85766739230748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 954875276826345544) (lf 6107586579) (lf 6107586579)) (node (lf 974951) (lf 8560181037701221892104) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 102263910105146) (lf 8191327255104513048646) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 125351036878888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354476007636) (lf 1117009263874228308) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178761) (lf 6124994653782087483412) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 15301927012) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 11543314476) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531981545509) (lf 936830094205911060) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 828752501456273430) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 57727112241189) (lf 1117004865827602456) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 123152416636980) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7674584199774221926408) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 85771235803164) (lf 8191327243009885143088) (lf 385055)) (node (lf 11745452199) (lf 918820090991411228) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 7114244168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136904835801273) (lf 7010429357724455305228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83418980840614172431630340) (lf 126452897726536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953575611) (lf 112155958018088) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 1035951066443415638) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 7231871355800711905300) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1026906483658555416) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1026915279752052780) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 118759604838488) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342661) (lf 7305703369191469744150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3219847) (lf 891813892429758502) (lf 1630343)) (node (lf 102816082665643) (lf 7114276888) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 112162668904506) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 8560054936911655288840) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 327687) (lf 1071965575314260038) (lf 1695903)) (node (lf 105564995961004) (lf 954848890023739420) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 16643981384) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249001663) (lf 7305649320498383061004) (lf 17249001663) (lf 17249001663))) (node (node (lf 86871553228934) (lf 13691314252) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695665) (lf 126450683035688) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 1035953265466703962) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 972878684514615316) (lf 3244315) (lf 3244315))) (node (node (lf 123158188490896) (lf 94562832187416) (lf 123158188490896) (lf 123158188490896)) (node (lf 48933703852103) (lf 125355869110316) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 6493884492663606050824) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178833) (lf 8560172038198548529174) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 891813891624452122) (lf 1138821)) (node (lf 29140078370853) (lf 918836583665713176) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 136347495497780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 8559955857719852957704) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 614411) (lf 9328558104) (lf 828759099868315690) (lf 614411)) (node (lf 130304007577771) (lf 1008892084880736284) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751244) (lf 1008911876090413120) (lf 123159329751244) (lf 123159329751244)) (node (lf 991349) (lf 7969849198544423469064) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 102263909990452) (lf 8191291225207982391364) (lf 1204243)) (node (lf 1396180759832051734) (lf 1008900880973791272) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 66526963769369) (lf 126457528238156) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 1044936278015803404) (lf 3219847) (lf 3219847))) (node (node (lf 102814874558611) (lf 136348770959446) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 11543150636) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1103464381204840456) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 8560289130689348747284) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3408231) (lf 8560054952304818077732) (lf 872488965)) (node (lf 3154452519) (lf 5771952152) (lf 3154452519) (lf 3154452519)) (node (lf 130306155323595) (lf 123151745466420) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930565173323) (lf 6125012661583527231496) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552966797) (lf 9329000472) (lf 972878686393663536) (lf 112711552966797)) (node (lf 4228259887) (lf 85767947190300) (lf 4228259887) (lf 4228259887)) (node (lf 116562394103954) (lf 13690830920) (lf 116562394103954) (lf 116562394103954)) (node (lf 2023655) (lf 8191291192222633558024) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 12483387450) (lf 8191291228506517274698) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1026922976333217832) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1026937270387376212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 15436177510) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678076771388835266596) (lf 936831194120192022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 8560027923010472411158) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 7969930278730879074340) (lf 11074183301)) (node (lf 26940786647049) (lf 1035944469373550616) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 15301640244) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 10470121500) (lf 1044939579503476798) (lf 1187979)) (node (lf 16040452263) (lf 1008892084880998428) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 7114276936) (lf 119311307415701) (lf 119311307415701)) (node (lf 9187586568371679461560) (lf 7674512144379207122956) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 954848892909928580) (lf 589835) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325087) (lf 112157300195368) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034775) (lf 1035953265466703958) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 8560036929110215540756) (lf 3227925) (lf 3227925))) (node (node (lf 12953313437) (lf 1116978477548142616) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768226848774) (lf 1116987273641639980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 1103496271203270726) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 891813891356016662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 999900283486847014) (lf 40134926016521)) (node (lf 783720904639398026) (lf 1035951066443415576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1008908577555529786) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 7453277314084833198088) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 136348502523944) (lf 972891881070067792) (lf 1140957193)) (node (lf 105564995944592) (lf 1116978477548617756) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426882133) (lf 954875278302806092) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577716415) (lf 7305658327697637818380) (lf 16577716415) (lf 16577716415))) (node (node (lf 13745439023113) (lf 116557561413716) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1035951066443415592) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 136347495776346) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 7969849205141493235732) (lf 3375389) (lf 3375389))) (node (node (lf 3422855203) (lf 1026915279751708696) (lf 3422855203) (lf 3422855203)) (node (lf 48933166964745) (lf 136350985551916) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 7305541231908302716936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277139) (lf 8191246163922941165590) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 6272631660065350516762) (lf 286725)) (node (lf 12013838499) (lf 4832264216) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 1116994970222805044) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266394310) (lf 6051198663690790535176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 79791760605869319544422404) (lf 9059893259) (lf 7674728331454972461094) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 15301640216) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 12483117114) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 855785093397463048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 954857688062918700) (lf 1071975470918910040) (lf 5436219409)) (node (lf 483379) (lf 1026906484061798428) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 1008918473160212556) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753462083774) (lf 7969759128750899150860) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1261056275853262868) (lf 1117009263874179079) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 6644392003) (lf 1117018059967332392) (lf 6644392003) (lf 6644392003)) (node (lf 15101321425) (lf 15033253984) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 8191237155624174780436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3342687) (lf 7969885237237047148570) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 12482723864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112163810721930) (lf 13690830900) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500509225) (lf 6493929528659879837704) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 116553869885447) (lf 936849888971980842) (lf 1155085)) (node (lf 130304007577765) (lf 774704901304713244) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734800) (lf 105560230543424) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269))) (node (node (lf 3422740499) (lf 9060401204) (lf 7969903275824812474438) (lf 3422740499)) (node (lf 2031801) (lf 102258474123304) (lf 2031801) (lf 2031801)) (node (lf 103972048137830297449857048) (lf 1026937269984608340) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293443) (lf 8191246158425383026700) (lf 3293443) (lf 3293443))) (node (node (lf 837755303000948874) (lf 1035951068658057312) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55530505183301) (lf 102266124582956) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 1103500665089097736) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7010456384819777716246) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3441003) (lf 882806693040783396) (lf 2483134469)) (node (lf 95668720124038) (lf 589848) (lf 95668720124038) (lf 95668720124038)) (node (lf 130306155323589) (lf 123151745499188) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 7969687068957837836296) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 85770967089180) (lf 7674728336952530599984) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1116978477548339228) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076821) (lf 1035944469373550664) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988264583256) (lf 5534689831825006821388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004497941) (lf 9060401224) (lf 8560289168072744091736) (lf 29139004497941)) (node (lf 855786745484361882) (lf 5771952168) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 136353669906516) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 6272631656766815633428) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 16644137080) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 954857684774584364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 134702523793446) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 7969741119849947774998) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3408249) (lf 828759099599880230) (lf 73735)) (node (lf 10920940888539839889416) (lf 123151745466392) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 954865381221662778) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 7969741112153366380552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 112159246352424) (lf 999906881764573252) (lf 1302667)) (node (lf 11215841098488869093392) (lf 8486421093999130017820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070629994644) (lf 15033172040) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007725) (lf 6051207673089068548108) (lf 1007725) (lf 1007725))) (node (node (lf 1677910035) (lf 136348770959432) (lf 1677910035) (lf 1677910035)) (node (lf 175926223028272) (lf 6040502312) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 868438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 7674638249566820237332) (lf 3277079) (lf 3277079))) (node (node (lf 15101075613) (lf 116553870016536) (lf 15101075613) (lf 15101075613)) (node (lf 126457193447558) (lf 1116987273641672748) (lf 126457193447558) (lf 126457193447558)) (node (lf 65427854647335) (lf 972891876976427088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195211) (lf 1071957876451164182) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 7969732114849716273178) (lf 286731)) (node (lf 15235080355) (lf 6040223768) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 116553870278708) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 828743704423596040) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79174032212100) (lf 85770966892568) (lf 7969885243834116915238) (lf 79174032212100)) (node (lf 26941055082509) (lf 136347495776280) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 12885491776) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 936849886690279432) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 94567328858156) (lf 7969885257028256448574) (lf 14026940557)) (node (lf 1387172460461703204) (lf 94561490010152) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769429) (lf 1117004865827717196) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105537) (lf 7674638245168773726220) (lf 2105537) (lf 2105537))) (node (node (lf 50031738724379) (lf 9328869462) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 837764092583641132) (lf 15235326147) (lf 15235326147)) (node (lf 17248821465) (lf 15301689444) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 8560181044298291658772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7305658340891777351716) (lf 1335435)) (node (lf 125355869642914) (lf 105558888153112) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 1008922871206674484) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 7305586267904576503816) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 9328836632) (lf 7674737340853250474026) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 8264916049926136627228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 125357211287616) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 9329000500) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 34638576050203) (lf 5771788328) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007636) (lf 1026937269984641108) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 8560262104693537964044) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873654468628) (lf 15033524320) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926090784102505085681668) (lf 94564040376364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 792710508485935116) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 6125057705276382412822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 1044936279626416164) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1026932871938015256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697860) (lf 737332) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693645) (lf 828752500516749320) (lf 7315693645) (lf 7315693645))) (node (node (lf 647185) (lf 954848891969896476) (lf 8191246178216592326704) (lf 647185)) (node (lf 11879702695) (lf 8412553052910864777244) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 123151745466440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775325369) (lf 6272559594774731063308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122309) (lf 123154362794056) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228341807) (lf 589864) (lf 4228341807) (lf 4228341807)) (node (lf 6510321749) (lf 737366) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7969732111551181389844) (lf 3211535) (lf 3211535))) (node (node (lf 1564831) (lf 918820090991050776) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 9150539918246993887276) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 134703463465030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 7305676347593705472022) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3506553) (lf 8560081975002093977638) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 136347495612440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 12482838586) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 7231889363602151653384) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 123154631229480) (lf 972886383511928902) (lf 1433735)) (node (lf 106114751783085) (lf 954848888949997596) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 15435874376) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 7674521151578461880332) (lf 2105581) (lf 2105581))) (node (node (lf 5838659603) (lf 1008918475777507404) (lf 5838659603) (lf 5838659603)) (node (lf 12953575601) (lf 704552) (lf 12953575601) (lf 12953575601)) (node (lf 15101321375) (lf 123152416637018) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 891813891221798932) (lf 3490073) (lf 3490073))) (node (node (lf 123158188507292) (lf 136347495235608) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964805) (lf 123156845821996) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 6051162634893771505672) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7305793441184017317910) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 828755800259641370) (lf 548899)) (node (lf 1351717) (lf 426008) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 126450682888244) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 7674512142180183867400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 106507) (lf 94567060045848) (lf 8560226090190170095654) (lf 106507)) (node (lf 11068532859376786243596) (lf 85766739132444) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 8265060184905422045248) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 1071957875511640072) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 11543863340) (lf 8191246189211708604484) (lf 1450129)) (node (lf 4228177943) (lf 918828887084204072) (lf 4228177943) (lf 4228177943)) (node (lf 66526426865689) (lf 9150593979034708475980) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 9329000534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 94564040212524) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 136354877866086) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8560226080294565445652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7305676355290286866468) (lf 1597603)) (node (lf 125355869642884) (lf 12885426200) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947084) (lf 14227767348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16644907238) (lf 8191029983444245594120) (lf 16644907238) (lf 16644907238))) (node (node (lf 112710479126669) (lf 125353386082328) (lf 891813893100847152) (lf 112710479126669)) (node (lf 1433647) (lf 918820090991247388) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 112155958018120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974935) (lf 7674755336560062316552) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 918836587893719098) (lf 8560262136579375169606) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 426024) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 51133398278219) (lf 1008922871877861460) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 6272568606372032331796) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 15301959780) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1116987273641525292) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 936830094608564244) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 7305649325995941199894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 26940786663433) (lf 116554004594712) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 15033172020) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676909) (lf 7969732104954111623176) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 85771235835932) (lf 891817192172601406) (lf 647199)) (node (lf 12819226795) (lf 954848888547246108) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 704584) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812360920) (lf 7231790286609372577804) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 117108525670547) (lf 9060565064) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575599) (lf 112156226453544) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 123152416637014) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 7305658332095684329492) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1035913683047514136) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 1035922479141011500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 134705745166440) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162439) (lf 7674638250666331865110) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 909828290939273254) (lf 40133852209157)) (node (lf 102815948431523) (lf 737304) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 954865381624414266) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1105960) (lf 936859785516154954) (lf 1695919)) (node (lf 97318457409680) (lf 116558702215196) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 954875277229064268) (lf 1777753) (lf 1777753)) (node (lf 17248805055) (lf 7969732107153134878732) (lf 17248805055) (lf 17248805055))) (node (node (lf 86871553228934) (lf 1117004867103031372) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248559289) (lf 7114276904) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 125351439925338) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277083) (lf 1044936278552674324) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 954857684640038936) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 9150611975841031946284) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288199) (lf 828739306377019400) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211601) (lf 7453376400973216923670) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 936849887898239002) (lf 1204357)) (node (lf 55528357437477) (lf 102260353220632) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 954875276826345524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731273269289) (lf 5682272789415183171592) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155211) (lf 102263909990424) (lf 7305703380186586021930) (lf 1155211)) (node (lf 95119232770189) (lf 1026906483658653724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 105560230510656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958565) (lf 8560145008904202862600) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 9060286516) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 1396180759026647062) (lf 1035922479140667432) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 66526426767385) (lf 13691076684) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 102815008776339) (lf 123154631229530) (lf 102815008776339) (lf 102815008776339)) (node (lf 42336097181763) (lf 1116987273641361452) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913024067) (lf 1103473177297993736) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 6051225692985136201750) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 828759099465662500) (lf 1409359877)) (node (lf 6912548903) (lf 6040387608) (lf 6912548903) (lf 6912548903)) (node (lf 114912724082829) (lf 125351037157428) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 828747002958528520) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 1105944) (lf 1044936280431722544) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1008892084880834588) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1117004865827602504) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8560226073697495678984) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 105562176667712) (lf 8191327257303536304202) (lf 1220629)) (node (lf 104466155454634) (lf 102261695397928) (lf 104466155454634) (lf 104466155454634)) (node (lf 104576584825608357357961290) (lf 125358553464916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 7453160227091591118868) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1106026) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8412634126500250615852) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304034852) (lf 1103500666028621846) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309887) (lf 6494001593950499291158) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 8191291207615796346916) (lf 13221666949)) (node (lf 57727649128485) (lf 116555346771992) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 1117018059967332404) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 828753600028393480) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 9328558120) (lf 891820490707484740) (lf 1187975)) (node (lf 16040583343) (lf 10469572636) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 737352) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854496202495295672) (lf 7969660049559096819724) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 116558702747794) (lf 1138760) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144299262110) (lf 13690830888) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034719) (lf 125351439925334) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277077) (lf 6494019607249497178132) (lf 3277077) (lf 3277077))) (node (node (lf 15100797085) (lf 94560953106456) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821735768159698950) (lf 1008900880974168108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1103500669249847366) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 909828289865531414) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 1044936279760633894) (lf 40134926082057)) (node (lf 837765199746654346) (lf 123152416636952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714439) (lf 102261695660090) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 7674638242969750470664) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 94567328546860) (lf 999913478834339920) (lf 3288473613)) (node (lf 1466419) (lf 1026906483659063324) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 116561923440716) (lf 48934106603545) (lf 48934106603545)) (node (lf 16040845503) (lf 7969741114352389636108) (lf 16040845503) (lf 16040845503))) (node (node (lf 48929945346069) (lf 1008922874092453972) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 123152416636968) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098192) (lf 16643981402) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440925) (lf 7305793440084505690132) (lf 3440925) (lf 3440925))) (node (node (lf 6644080675) (lf 94565113888792) (lf 6644080675) (lf 6644080675)) (node (lf 57729259986953) (lf 102259413696564) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 7674476113383164837896) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 8560181045397803286550) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 6493992588950267789338) (lf 548869)) (node (lf 15235063971) (lf 112155286732824) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 12885426228) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 6124985639985762959368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 79791760605869320014209030) (lf 9060024331) (lf 7969876236634862157862) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 126450951569432) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 136351925076026) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 882806691161735176) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 1044957171689521246) (lf 9731940489)) (node (lf 12550824099) (lf 125354795368476) (lf 12550824099) (lf 12550824099)) (node (lf 48934106505241) (lf 1026932871938129996) (lf 48934106505241) (lf 48934106505241)) (node (lf 135255903944894) (lf 8560054939110678544396) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10330573011789929414664) (lf 1117009263874179083) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13356277955) (lf 15435874344) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 1117015860944126048) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 7674737328758622568468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3408225) (lf 8560262112390119358490) (lf 1335431)) (node (lf 125905692565667) (lf 1116994970222805016) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 1117004865827602484) (lf 113263322349706) (lf 113263322349706)) (node (lf 13282128667113555558440) (lf 828744803935240200) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 116557292929048) (lf 972878685991010346) (lf 24740957921293)) (node (lf 130304007577741) (lf 7527046286976412385308) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 12885639232) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 8191237149027105013768) (lf 2007253) (lf 2007253))) (node (node (lf 5570224147) (lf 9328836660) (lf 8191264204709729747014) (lf 5570224147)) (node (lf 16644571321) (lf 4832264232) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 14227783764) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163))) (node (node (lf 837756402512576650) (lf 123154362876000) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 42336097181701) (lf 864785693569187884) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369789603) (lf 666609718516678668) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 7305604289999667413014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3457387) (lf 891813892295540772) (lf 4630618117)) (node (lf 1035923583015338118) (lf 136347495497752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 125351037190196) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 6125057697579801018376) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 85771235524636) (lf 7969876242132420296752) (lf 139275)) (node (lf 7449468967) (lf 837755297430192156) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 14227767368) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 5682263784414951669772) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 46731190542357) (lf 9328836680) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 123151745351720) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 123151745499222) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 774704900767711256) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 8412670155297269645356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132901) (lf 101166210834470) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506497) (lf 8560036930209727168534) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 3424633) (lf 7305703377987562766374) (lf 188423)) (node (lf 1400875) (lf 125351037157400) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 102260353335354) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 8560036922513145774088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 116557292929064) (lf 1044942878038360132) (lf 1433739)) (node (lf 11215908654132681342992) (lf 918820093004709916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1117015860944044104) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007709) (lf 6272568601973985820684) (lf 1007709) (lf 1007709))) (node (node (lf 2080579607) (lf 112159246434380) (lf 2080579607) (lf 2080579607)) (node (lf 21475369008) (lf 123151745466408) (lf 21475369008) (lf 21475369008)) (node (lf 12913153249393488019486) (lf 136347495776342) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 7969786154746709934100) (lf 3293463) (lf 3293463))) (node (node (lf 15101075601) (lf 5771690008) (lf 15101075601) (lf 15101075601)) (node (lf 126457663250566) (lf 8412724198492798189612) (lf 126457663250566) (lf 126457663250566)) (node (lf 108203214782563847118798886) (lf 1044949471014486096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 7305766419586253045782) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 828753601236353050) (lf 548875)) (node (lf 12013887651) (lf 123151745187864) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 5771952180) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 7010429355525432049672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9664798854) (lf 85771235328024) (lf 8560181054193896308774) (lf 9664798854)) (node (lf 59926403915789) (lf 16643981336) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553310987325458780586000) (lf 1116998268757803072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 972878683709308936) (lf 2023635) (lf 2023635))) (node (node (lf 1187977) (lf 1008900883859898412) (lf 8560181067388035842110) (lf 1187977)) (node (lf 1387172460461703188) (lf 837764092583575592) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332377) (lf 8412724216084984234060) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 7969786150348663422988) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 123154362794070) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 918828887084269612) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 1117018059967381604) (lf 17248821457) (lf 17248821457)) (node (lf 3457321) (lf 7674755343157132083220) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3375461) (lf 7674593222366639472676) (lf 1597579)) (node (lf 1026915284114751620) (lf 1026926274868150296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1026937269984591924) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080093924) (lf 7453160220494521352200) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 9060433944) (lf 7969885246033140170794) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 8412490002516081475612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 12885770304) (lf 5839151171) (lf 5839151171)) (node (lf 991351) (lf 7969885227341442498568) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 1138740) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 32439015923739) (lf 6040223784) (lf 32439015923739) (lf 32439015923739)) (node (lf 16644776148) (lf 116555346821204) (lf 16644776148) (lf 16644776148)) (node (lf 3514795) (lf 5682272796012252938260) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873654468620) (lf 1117015861950873696) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 1008900880974020652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1103489670777962516) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 6272631657866327261206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 7305766427282834440228) (lf 10000343173)) (node (lf 26940786663461) (lf 1035940071326973976) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 136347495645236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693613) (lf 7231862342004387381256) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 954848892238331932) (lf 8560181059691454447664) (lf 385035)) (node (lf 12819243183) (lf 864776895194464284) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 125351037157448) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956185305) (lf 6493920523659648335884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83417800140907063963435012) (lf 123151745351691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341791) (lf 136347495497768) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 136347495645270) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 6494001592850987663380) (lf 3244303) (lf 3244303))) (node (node (lf 1826975) (lf 954848888546885656) (lf 1826975) (lf 1826975)) (node (lf 56629748359235) (lf 94564040491052) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041039229092) (lf 114361558278224) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 7969759134248457289750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3539321) (lf 855785095410728998) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 123151745499160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 1116994970222919738) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7674611221371986198536) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 126453166161960) (lf 999907981276201030) (lf 1695879)) (node (lf 106114751766673) (lf 8412670146501176623132) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 868424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 6051225687487578062860) (lf 2007277) (lf 2007277))) (node (node (lf 5838725143) (lf 1008918476045942860) (lf 5838725143) (lf 5838725143)) (node (lf 17248559295) (lf 136347495612456) (lf 17248559295) (lf 17248559295)) (node (lf 123160269275294) (lf 15033172058) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 909828289731313684) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880251736208) (lf 94561490010136) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 6124949611188743929864) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 7674728322658879438870) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 7305703371390492999706) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 136347495333912) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979623499) (lf 7114129460) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 7969660047360073564168) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 221195) (lf 94567328481304) (lf 8191327237512327004198) (lf 221195)) (node (lf 97318390292645) (lf 918820090991149084) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 112163071557696) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7305766411889671651336) (lf 1728691) (lf 1728691))) (node (node (lf 1712273) (lf 1116987274648551468) (lf 8560181070686570725444) (lf 1712273)) (node (lf 7986274327) (lf 954857684640038952) (lf 7986274327) (lf 7986274327)) (node (lf 66526963769417) (lf 1026932872340865100) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1106006) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 1008900880973856812) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 16643981418) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 8191327227616722354196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7453250307880231714852) (lf 7158066364012550996100)) (node (lf 1368103) (lf 112155286896664) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1117009263874179124) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16644907236) (lf 8559964864919107715080) (lf 16644907236) (lf 16644907236))) (node (node (lf 95118293049477) (lf 126452897726488) (lf 909828291610361904) (lf 95118293049477)) (node (lf 3288719403) (lf 954848888547082268) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 112156226453576) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 8560199052099731406856) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 102263641784378) (lf 8781623065464292442182) (lf 12013756563)) (node (lf 105015911276715) (lf 136347495333928) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398212635) (lf 123159530176596) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 7010438369321756573716) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 15436144742) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 7822338316140471222316) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280612) (lf 1103489670912180246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 7674584207470803320854) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 57727649128487) (lf 1008922871206674456) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1117015860944044084) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 8560027915313891016712) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 1008892087766876188) (lf 936853188446388286) (lf 647215)) (node (lf 16040452267) (lf 85767678918684) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 136347495612488) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360888) (lf 7305577262904345001996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670533) (lf 589831) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575583) (lf 1008918473160097832) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 15033172054) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7674593213570546450452) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 85769020735512) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 94565114232876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7969786155846221561878) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134925950981) (lf 3391869) (lf 936849888703545382) (lf 40134925950981)) (node (lf 102816082649251) (lf 136347495645208) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7231916385199915925512) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 327691) (lf 972888582535184458) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 8265096220299510841420) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577847519) (lf 8560027917512914272268) (lf 16577847519) (lf 16577847519))) (node (node (lf 10134634630) (lf 116557292945492) (lf 10134634630) (lf 10134634630)) (node (lf 17248559281) (lf 737320) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457348696) (lf 15301640282) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293467) (lf 1071957876316946452) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 94563771711512) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 11543593004) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288167) (lf 7010393326728413020168) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 7674737329858134196246) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 972878684917268506) (lf 1335429)) (node (lf 55528894308389) (lf 102260621656088) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 112156226453556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500738633) (lf 6051207670890045292552) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1269899) (lf 9060286488) (lf 7969786166841337839658) (lf 1269899)) (node (lf 130303739125925) (lf 85769020833820) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912791199888) (lf 12885606464) (lf 114912791199888) (lf 114912791199888)) (node (lf 958549) (lf 7305793433487435923464) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 9328721972) (lf 8191327254005001420868) (lf 1812111379)) (node (lf 1573049) (lf 94565113888808) (lf 1573049) (lf 1573049)) (node (lf 103971162662587912732344344) (lf 1117004865827848268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 9329000538) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530236715075) (lf 837764094462738476) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024035) (lf 134702523547656) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 6125012669280108625942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 6912532515) (lf 123151745351704) (lf 6912532515) (lf 6912532515)) (node (lf 130305886871749) (lf 126450683002932) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261609034) (lf 7010456377123196321800) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7526974222789667537028) (lf 136348502523928) (lf 1071957878195994672) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1026906483658752028) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 116554004594760) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295513) (lf 8191327221019652587528) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29138736029715) (lf 105562445135936) (lf 8560262138778398425162) (lf 29138736029715)) (node (lf 104466155454618) (lf 12482723880) (lf 104466155454618) (lf 104466155454618)) (node (lf 104576584825608357357961242) (lf 126458065109076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 7674521155976508391444) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1138794) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 918828889097732140) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132963) (lf 765696606900404250) (lf 130307766132963) (lf 130307766132963)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 57727112224777) (lf 14227767320) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 868404) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 7231871349203642138632) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 102263909990440) (lf 909834889216999492) (lf 1302673)) (node (lf 1450033) (lf 7822338307344378200092) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 136347495645256) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 116558232961156) (lf 136347495497735) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 116554004594728) (lf 1581121) (lf 1581121)) (node (lf 53332690001999) (lf 15301640278) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162391) (lf 828755799856988180) (lf 3162391) (lf 3162391))) (node (node (lf 15101075615) (lf 3489988632) (lf 15101075615) (lf 15101075615)) (node (lf 127007486173379) (lf 1035922479141044268) (lf 127007486173379) (lf 127007486173379)) (node (lf 56631493189671) (lf 1103503967784779846) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 936849887629803542) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 1071957877524906022) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 15033171992) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040845519) (lf 123157785346106) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7969786148149640167432) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 837764098019508268) (lf 1044949475108126800) (lf 5435957261)) (node (lf 434227) (lf 1116978477548650524) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 9150539935839179931724) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999085790) (lf 828755799320117260) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 48929945346057) (lf 1035944471588290644) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 15033172008) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 8486529217773582450784) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 7453367392674450538516) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 11543085080) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1026922976333217844) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 7969624018563054534664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 7969930271034297679894) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7614182f08e37005c06c871b0e314a6e4118794a53304a494a52978fe6125294ac06f03ae05d2949c36b06511f4643087d0a523080c157528f80de072c0ba47df8f7e1f7a946c36905f147060db91c0a45f48bc06c528b840608aa944c74d01b11c8e19680d90e460642943c7c506cd496e02d925aa50b1af4192528380ca03ec055808125031cdc3a1426d865a09b293fc545095a156c29f521380e2484a93cc0f124f149f604c826ca4f70b841b347b790f21eda93cc0df05f149b6085926ca4ef045417c52758ff21efc3a443e180e611bc1c383e0a4e71e54938c8230e8d49be16682f8a493027408582a324911f1643387c48e4f1c9c3fc47258f2a005c4118724a4db0a8c17a4245859a0912935c6c324d31bac432887910ed1e3e42a878ea4cf027c09581b1034905de037812902ed1b1634d84ab0a2a151c3625213859a484a932c4a50aed206e43c881aa4c71abc361831904ae0d82433c86910cd49863a980d88fff21e43ff51b98d420c0418747918f2246e4171525f86020c3290bc109242d1d663ac88730e69497623980f68f0b041c3c2525b840208aa929c6a124a505ce03781d502e5022e00e808aa4a70c04929525990e21e42028c05123151e264308788a4af07540bc473790c21cda0bcc06f02f149360348255249949561af82e8a4a70c3439783328f6b220c3da5251822e162c0f852378f2648dc172524f809e462a926c03d00fd1d064398740a497486c17251618d0a1bac8b08856a4471a14911882ea493015c05e524790e61e4a91fc069247d491606c80ad245f1d2c438873e8f0b027402680bc8e571f7c393c0d90e561d5238bc7850f161c5c39387330fba48ba3ecc74f01b11c7e06c874b0e9e1c5c38f87330fb248be9178082a48721843ec52418f16208c3ee523f83fe090291ec38309da0f7291dc051011948e605582e30e8248de439879ca46b028c919c46d01ed1d8e4308762a4631d8c430874e8f431c9c3d0522f800e0f5a90bc09d036e485a3afc8710ebd48b610f8b9aa43301fc06c92190e6548ae03882448eeb213c3ba5227a44e1e123f4c8710f091dc643987708fab21c43ea47238ee21c6e439874c8017064c3b887750e361c8c3a687e901b2002c20c41a3813e068a914c1070111489e4388732a44b21cc3ac52239106215a11ac0a10469468e05191a2a4431c9c3c5484390f2210a90fc78b01b21c9c3a9423585aa09f2116c22d003e08d290ec2e3243703643cd921990e21d2a90bc0550179485603882d924270804122521189b6057a907c073070e0f92906c021006a08aa8fdc05322e121d643a86ea8f6727dc28289f2834f027c0d347318e621eca397d1fb0f690836105820d0d311b1626688050d8a1cbc436520b8d4e1bc2904c0b508a9481e35586190d8148160c681aca3d747ac3da520390ca1e9643c87a48e5b219c39687c506c1480638b87f309211f1e415872f0f8e0d8a8ffc207006d47f61018057045d1f063e087af91061eba3d3c7a706c61cb43e251fb91061e8a8fcc30f234b1bac8d287a6a3ef1a6c36251f582d60c6a42dc2ff047a0c6240cc85b0d09200643488008ef72064441877aa3e71adc380476d8e5e1db28f8c07d0a0e38ca8f7c7fd23db220c40c51eb9106218a8f4c7fd1013220c40451e7867e0d04183827a8efb1df48f2c8690f4d478e01880330b59478610882d704f5477e35a850323bb05ac27851db85aa09e28ecc2d304f5475e32983b9089912ce25584b3075a005c3e688710e29475636091d38aea129643388691051126e24d80e30949474635284dca39f1c2436b51cd8d3e13e425484caa397007401983c2840b08141018342a3930cfc1a180a104060b5413d51c788f6464a8e2c353067d107e1c7841ea387028c23a838f084d47060948158a37f46fc75c83f51d5d1b7638786dca37f46c475e83f91d5946f60ac8031046146ee3c291b990e21e6a8dbc0df01c615ba8dac70d0de146ce07180f303d546c620583f31d6546be03983e08117043c04551ad8fb61d964278764a3570f8c2fac5eb0bea1a628d4c0e901de00da8d3c6eb10664696434887a840f08141038698a34711dc21351a180e61b5435c83e8a33f1b4c299519d8cae2fca8cdc10f039607a28ccc47f01ed465e09784baa32b11c48c9c1cf0add464635c86daa31f1164249518d821e072c0f5518b821e02320f9c0dd01d607ba0f6c1f301be07b28c4c6a30d6e1b628c3c47109450236036808ca30b04548c1c37105f1460635b86bb0c59107e0518475083d45fe2c786f0a2fb160c378517b839e45e60f481eb22ef1c4c378516f81460e248b7517588de45ce039838707c545c60368113011545be21c846d083d45b623783e0a2d71bac1b0887710f21f0a8b4c6af0a361b12344c6890de1459e2a486e1082e19248b2c53d22c71bac40c9161910621d28afc2d704f9457634d86c30b6e456e432883190f220c28acc29122af1bac3cc885510f9455632b86f0a2a71b842a484170a854546300824ca29f1a6c35685090d89453609c81a0a293452469b914b89f6355a8a4c5010a1a349a8a3c69b0d5e1b12655c4b7097200da650c6e3060a0d24198424d84120b4c1264c9b8a8a1b842ad84ad0a79322e64d85010a0a322a64dcc890a2e326a647cca1195613fc6474263847a098a360c69b0d81) (ReplayFast.packedGroup 6 0xf12993c82d0eaa1ccc3ef8083000e0f52992c57f09454c8e2638150a64307642b75315a62a0d7298fc75d0e414c76195835c8f27040415b8099050e00ec3c9432f865e458298dc20704654c6639b8082a62f1ca43d1531585ba1bfa989d17f03e14c4622480c0a60711f407b52e7a34e16ea971c5c9078d4b268f6853ca5831cc434252bb8b924ade1c383c6a54f045c0f5528386d60c7a938c6eb071b1f241b1438b871a0e2c34c525380ae0aa422580c0a4830704416523d8da20c8291cc709231148de15b828503f248dc137521f809e02328dfc2b9049e468607e8045051a46828dec117093946c62519303093d1e7602a81b70f3946ae92083d68017026c0054791856e1e428d0c0952471323e04a92e2896701a490f44b1896212ca645c0732355220e04d92a691030ae495b472b88c21caa38bc06b0e2d09b604c826c90ff040c964487d88c648f243dc095250521e635191a090e718448df487180b646f2434cc8b191d218603992e690bf116c95d4855812a4b02429c6e324a5214602d822a909f10348d8408380ca020a03fc06500fd0216032808481030194040408780ca021a321c6df0c85190636f86408c7f1b7c31f45418dc2150229ec6e10a7916e634e85b88b771a742dd4191812e0642057c095015d02c604a80b084df02641374193812e064a0cac09703290f6603583d887af01ac1eb40ab812a02aa20dc09b08350f5603583d487bb01ac1ee43db80d60f6a120c069048105c603381708833026c20c441d81361072056c09501590c463508310861f1a8418743138d420c4a267c69f099d134e34f84d289a31a7c26844cd8d3e1332186c6a1061909c604c82708d871a6c36143318dc60cc22a1c6e10a8514fe370853e866b1b8c19a43338dc60cca363c69b0d8d132e34f84ca8b7b1a742de45b58d3a16d22dbc69d0b6d20664348818901b21a4406483390d220ca425c87910bd1c76430871c907b218441e481390c2204a3c1c8610f051d6e430875a905b21c4938471590e21c523f1c87110951f2e43887e28f931f2c3e447bb8f961eea3d6c7cb0f5920ae416882a904320b4410480f905a203a402c82d10091fc641687f08eff20b43bf484790aa211a3f7c8550fdd1f8642a87e0906b215441a472991061ca2420c88310811efe3df8852904b1efc41248178f7e205a3fcc7bf0ff11f4e3df87d29047208c428483f904620fa25ac84f0969205642788148e3321cc38c47cf90e61f3a3c0c8730f011bae44086ea90ef21fc375485f90ee1baa42ec87d0dd5215e43d86ea8d0b217c34247fb90ba1a12394c8570d0912d63fd84b4802f1ca400b47218e42005a38ec71d002d1c6638c80168e2b1c5400b530f88de4b5a122c0710489497e350925ea4ff1b8493f51e1814247828ecc0a123b1476e05091daa39f1a8c8e7530d8b02471a36ec6a30db94676329919ca3231a8c8c8516d80e645b2062c09d0189030604e80c08b9f1a942e7515180e24542210c0a3084110960518424849301c4124424780e2091a125c07104950a06050828084f3028413c427b814209ea13ec0a104f909fe050827e8dab1a8c36a44df8d4e137a047c06d011d02fe04e80be817b027405e40c3813a030a0bac06f02e9173635285cc8bab1a942ea45d18d4a17422e9c6a50ba5139635384e489c31a9c27044dd8d4e1372271c6a709c51b5e35186d68db71a8c36d46d98d461b628a6c09f2299068604f81a0833f027c0cf41a5813e06921f2c07307c90f9e03983e6a617044c91d530980a6462a126c07104994c1e38586f08f231e4413753058ca61bc23ccc8550f314936080924ca60711248bf530186ea1bc4329822ea5b3072c0bc479d8212027405f80bd0f2b07ac97f81e88f2709bc3c9879510e6208c3ce874705c602ac1af92d8a45301340379228811701bc0e5808aa5ff1c4c8aa52fd849e0b9297dc657089946562c29194a5f317241e243e3804a00cc1f152f7839e16040f543e980e60fa297ac11709454bce36985308f7b208c3de47ed8f7e1fb23b7c8710edd4bc604a80fd051a011405552ef84024bb616d922aa5d7072c07b52e9840208ba8afc0a122bd14ee29d853722c145c623d860e8ea301348b840d98ea20362973c11908de03da972c47101ed4ac600b92b10e850226013801f01114b8e91780aea5c301348c5408b811605d2048c05301214b7e16882f88ebb213c3ae520185060b923a5c0d924021d2a96ec7d50e651cae032809b0e564ae296dc7710fad4b660d481e8a5af01c42fc83e68e9b03643f2874ca5ab1f5c3f2c8730fc94b4e05082cb01ed108e0518422a5a3045407b52cf80ca03643a588710e66020c002921ea59b04540f5523181b248c40b844278146109a965c071059a03da964c403091d4b1e07180f505e94b1612a82e4a5871ad48b052b3a566109a960c03b015d1d4e06c8753257f208c4288662a57b038c17c52a78202118495352b988b201941c192b8a577019495cc3f707ad4ade08084670bba4a9a3a7c74f01b14ad691780aaa56700a407b474f8e9e1cdc04147558eaa0362958c8610e394abe26d8532a55b037c955c0f105e94aa639b87f6a54f09841fe871f80ca1c7a938c74b01b1487e90f824090b321e442c86848f1749c43c552a58b16128a951c05b02b14a860328251007e01fa94fc7370f3d)) (q (ReplayFast.packedGroup 6 0x232a463c8d501d2039429388cb11a615bc46b807d02d6156c71a48a98306231c464889b029622a2464c147028a248a463c88f118e0524467418381ce00b491588df11920c14463830f0f561db4460888f0056006c0ac80db011a0dac0c1807d1195237e015801b02b2039c016922b01b6023479a889d1236237c17f830f0f561db41b5818300fa24ca0c1c1831c1e0c547034f358056006c0ac8dbf01ce00b4915948f060a028404f9493061e1e8ca488f3502d60c544c6818d1e813cd679a832d1e5d524e04f8929124e06340b58f2ea9230c143d787b5066606344c691f58d6a47d2a47c305013e226c458830f031a1e8c7978f410f6a0c54199548d895213f426651e98aaa1ad40b584fd028e13c48f484cca917153c42b5489882e190aa43c4cd200f0c3c802c7ad100d3bbe04e80a1013e3bbc8028287200d521604e80a106e20aaa998c01b005a08aa6dfc0e5005605d22f4c5e90d310cd637180a1013e0cd46df9330a907211c32053ad88c24eb2a40c01b005a08c29e5d3cb0c8151fe0c6899ea8fb1b8c425492d91fa192c49654698dc651a2a3dc9b50c8e26faa3cc6af28f151be3d6946ea8f30c6c398d1f70e6221baa3bc86d228d51d62518450927f0d24386893ea8e700ec040928110a951c607380db05e94f769ee8856a7df4fbc265546f90de1b0aa36c2cd28c551ae02c80c0851f1a843d2884b051e0c4aa34c64b04d621d43da8330841f083c1088698a8cf1a641088342a8cb026415b9260a8c70804123546180d207dc38a545f88ca0e0c2f183dca8bb048c918545b8136118c416545984c241f2a2bc2c5038e1f62111c25103ee088aa2ac1d10676067aa29c11528a3073407b544f887e1bc2a26c1152897073c07b544988fa0f9aa23c2cb05e95116237849ea8870b2c14b820304f151060e682cf06da0d72a1fc61f19d950f68ad86c2a877165c2dd5439885a10ac76a54378a9250d634d9433a4d2451aa18cedd02fe3b12a17c17b03023f5aa16c31f0db150ae08b81091db550a631e9236a84f00ec21680aca84b14e420c5273850e49caa11c05b02bd49ce055927324f950860de81230321507e9548490a83b4a04055541b905621da9b4c0fb00764d8c2c2849d03524da2991c04b2645506631e8660a82f028416a80f6a82b101c26380810eb31d640a84f39807e010479892531e71504e09b81a6a8230e1c02c844b018219541e4523180ce48c2a07c05f281b1724118540b856e07e4142826ea81311a42ec83d6a80f04c40ba53f588ea4fd2a02c1d106760b541ae51db8676476a414c54d0aea209c41487ff10ce134c26683ef0cea1b02a01c2a705f7042c06042f385f60384179540198c64ffe59a862118b54ff62ca85b6a7f712a427b84cca7f31c44378415d82c600740ae53f789ba1a4c2e653f5871e0fa29f9c83310890f2e18886810b750f061e0802107954fc617f87ad06194fbe4028876a77f191c9df53ed8e2616429f5c85d108e190a9f4c3b90ba54f9e27d93df09994f964138574a7c70e6c26e53e18b4e00da9efc80510da47da9eec80109994f6e43291f6a7b31a9498253d782ae138a9eac5a70b4a00da9e9c50d09960e6c22a84810af94ede2a393b6a7a31f141b153cf83c6077407b53cd89f64ef29e5c84710b94f261a38362a78f1bac33891f6a78b49a436053c386020cd29e0c20304f54efe04d809927714ef693491f6a77749fc40e886723ed4ee62cb8642a76f12ac2a153b580d21f7492192210fb2003412053b38136119441653b1813a042407b5023803a08aa7f5c059017d3ea602d82309f4b3e940de8fea9f4b3ea47d281c520453ea60e181bf038e3ea29b1c11726c53fae0e081bf1fd54ebe3a087d69e1b040c07d81011e194eb61c183fd27570f5c96e8082a5cb073c08b92e4a753010408082610812020a9d3c0fd085e011c64753a5a18e432c20390c2a18f0fc41fd90c6a747013405f53a182624a3a9cfc65708a54e7607f8047086202ba9cdc2f5273303d424f5393a726485c0db8055054e07b40b186a722fd4e5e2c686f0a277046417a51278afe15ba2ffc5ff08ba119c89145ffa276116c89345fb806604b409783e90bf617fc34c53958b5a1a629c9d217036e015415381630d4e4e2a9c8c09d03710e4e1c983910d311c8e04c82c10e45489e9138240a71f162c24d538d87160f0a250c4a127170ddc37844a1a2fe0be417d80f5017612829c4c46f07d14c461539310a70f206440e853ca70b0b3c9c1c11506da0bc29c0c57109454dfe088808ea6fb046417c537b822a4d829bcc73308ba20b20eac06f03aa03da9bbc58503e14dd60188158a6e700ec201843101024dc694080aca6df1fe424a536d803a02329b5c2d105e94bae03792eaa67b0e1c99e5369885202b29b3c36d059e49da9b2c115093d4d8e2c281eea6c30db417c535f83b20d729aec58b233d4d6e19681bf03214d661b482cf05f146660ec9198a6af0df41ea535580be0f0a9a9c033235d466616e9198a6a311ec1f3534fa44a05429a6c387269711ec8d7534986020cc29a3c43101594d161e3865308a14d0e2549316a683172499fc3c5006a08c299ec5f107d14cee1038230a67305c43b28720a66f04240f451b1821246c299ac6d30c6d4cce15486f0a6631ed443a532f8bae18d2996c387235d4cae1199329806a) (ReplayFast.packedGroup 6 0x38d42758eb09f5713ac4cb4fa381d603740f8871123113e86012801902bd3e7e0bd8fde9f3b25dc0a489249ed3093c7414f418032009c3298f3d8cae08ca797c7a5061d3bbe71f86d300e601bc77788e1131a3cbc71d8ff707fa4002797c06f00da38ec7184eef9c7e1b4c4dd86b701de037479784a31ddd3cd60b589449ddf01cc038806d0032009c777823113523cd47568ebd1cc617744db4f3580e201f44a9823d212a09841b890689e5f1adc0388019004e227c4c68eef1e5e08c479a89a9212a08f445b4f3580e601c41fe825921153cbe039807100da3ab475e8e630bba188c45b88b5935222d2462c0ed01ba0be2178c29705e12236462888c9dff3da470582591e9d3bc680291b89ddf01c40368eef1de240bc12c8e529de301c4036825304be398a777c07100da3af484a825120bd38fe3518e3e9cdf22dc44f83d3115538fe07780ed01ba01c4037806d09463f7c83b8e8d137638ec12a82512172412417a82a5236938ee4488dbf82d623a2617c07100da3974832825b2055284612a8251207926fe11e8952937703ac4dac0dd03e126b612a8890935301cc03889a18b46182a4cfc07300da3a2412a90b4932b00640138230931b03bc06e84a29303007c915497b857212ca38bc71704811f063e0836292e31a4c34b821292d30df41f683d492bb07dc49fc2c7048124ee98c87f689c30084014802f006a32ac27049398fa21f9a497c47d07d124b62fc9462925303cc493c0e303e1248e220891b8712108248ac20d245500461968287122a06440018011120d24563bb877525361d1413680050155243e141828704f639ba486c5390329241e15b927291ff019c0e2926091f30dac19e48cd872e1a62453d3d10d8d207e423881e9133226445389d302922bba453c1450296296244cca11157e051c617488d911a229c0a58898918b23e44628149119923e60a3814512411dee0388247005a03da0d7c77b035d236e35d86fe91a7194421944cf8c9a234a1e5c3a90796133c33f86830b76233c18743cb9006201c41a87ad079523662cb85b491ab19d433b948691a70e9430f85b491870734a0b48c18cae02ec15748b18d422302456ce5d20e20fc483948a381ce00b4915818301d2028c050866b11f226ec4df823d113b418c83a863d20fd223e47c862512b91ee635c87110dad15e642b91e506190cc69138082812724ec0c18dbf0af21c4c0f280930662242c8c488c3014600ac00d809f0a4e056c48388970952051c0b591e91e5e3cf429c890c8663060c0f28dbf0662234c46c826b0142223c0b58fca8663060c3898dbf066206348c4809f013a3bc405480a10a4e162c36c897112d2228c135816b1f411b66051809d005e006c9a2844e8663060c38986d9066209ac4cf46d9868e1c4c35b86d90b021c0a198c30506621ee440086b70db22634293897b1162226e2aa81472919024e04989c48f771acc2cd91608af3024c2bc89c48b7f08742de457983061c443dd86b70dae1b6429586a301460274015802d013e06e4378857909ae136c227830b0d3216fc32c47bb81ca036c0f5457981d2036c2514335805a48aa199c30b0d310a2ea0d8576812736fc0c1891501260cd446d89a10d36039c04e80a1005a027c2a5818d060a1b8c80a8ef11f460a2c37587bb06660c54915900e866b07944d64093922a024c19a434f882e326a19ac69b0dc60cd446a888f0a8a45a4432884b0c96236219ac5710d361b8c04e809f037204f419a8545069e1bac42587ad10ca45a48dc889a869f03a406d80a3013a1914328947511390cd634d88b1125223fc8b4428f90ca451a049cdbf03062454147869b0aa21b8c049864f10ea47b40d48571066a267c456927f13290cd6371864f10ea210418280e901ca09ac2cb9469066a19041a3818d0cb624fc053c56f0e09024e35785510d361b8c051809d0126028404f890f10ee212c415886522d247dc2808995060a15441359469202a3f2c77f90a3069e0d34053945d08b2118c2bc490f8146027432286510c9622744da89810772114a147c915030615442869477100a12f40d486e3013a00ac00d890f02960584266867523ee3b441478864921f14342a8869b0dc6451c432892d109523fe43287a5237123b618788df8f5a21bc8fb48dd813a028415782ab0caa520246bc5b7119f20d43d448cb85fe051418748c985fe0c3a463c4650ea523068d2925e9173165c2db418383060c92456d47f11b1227632589708307060c49781e506e21c44351809d013e1a8437881b90c8a04f444e88ad11fe243448786e3237215148d248ad803600b4a4286550461227632282ff0d42006c016828304560c3c3d689a10dc2227437548a9882e18fa44ec0a30142151449c88ed04363bbc4d4853704d640da43cc09d0056006c04f8878912712ac266487982be06e2429c13d0371060e073802d245636fc45481831182006c06d808d01ca231c44d889d112622c40c688ad10f2214c29381ea90f3224c06d801b011a00b404f8f9f1c3a08f4128825911723e747d5862b0461214e06d801b011a1c44074802f013e2324429901309d60dac80883e910f217c48f94853862a094442948c9813e38ec18a836b1c7d231e0a2891b11ba24a40c688c702d6249a463c09f1c3a01f448f48c18036036c046888f1182231c469816b23e2))) (q (q (ReplayFast.packedGroup 6 0x18da869c0250032484403990d307ee160488a50d38b16160488d49ab84a24122306c60d13553e6e07580dd00e607ac0f881a9036e0d7c8df8f229f2f21943d288c89f2701cc038908d21a6422a7c5d057081a41527c2cf85081a103c89a4f85a25610448974e199f0a3864039806d1c2618347cb4f859c3201cc0368e131f0a3e1c2068f890b023e2a7c2c0731c323e2c2c2898c9c3303bc06e8e1907ee0ff41fd8f851f323e549928f9a9f0b38643068f85131a3e4a475c25511d53e4e1f883f71f263e027cbc8b300fa23aa7c9cf93132a3d2a7c9c0711eae09444754f859c320fc41fd83f71f0a16142c08f909f0b36bc7cb8f931f0a4abe2c49207088a1bc2903c0ef01ba127a70cc06d1c32481c4da902f0a62385a903c06d0b0216144d3ce1707e638524d1c39b0b2617044d189a70c8e16d27b4c4a31c2918362b889b5290e183245fc7a90f1e099245bc3ef1d4518364da93190c1a03bc06e806d094614c475c48b58b2e191c2db4829917e47dc90386c70d5222dc308861f116917962d185ce8bbf3da473341658c6e18d42d185d2824f03b406e86370caa0bd2092c2b900c64a244bd87190bca177c09281270e52059443186c1117d18368e788290c224c6495783fb0c1a1b1c436882b0af5527e2ca85b48c1b4abc1fd83f11052183498c89b501de037403880270946424488c949b20b6094447d549d80e2424415c825101d603740f581f1035206dc1af91a11e51526e2e48fa8a55f26d4a43931901de0374039949c9053183498c80ef01ba01cc414949b08221024957949d894644aa957c9b501de037403992af09464442a4dc9b5290e01cc4da8531226920a64da83f107fa0fec4148531224120a61fd83fd0c1a4c644da80ef01ba4abc25191428c1b4c6407780dd105218341fe91d389463e52472c7a50625183698c80ef01ba01cc47246098c1a1a343044829a63203bc06e8073105223962518f8690534c641f883fb131a3e0441488e5136a18da472c0711eae18444da83b90b923d2c12888fb11ca1b1c2a791d290530fec1f8898d1f0201c47ab89b5185e3d2c12888289b5f00a400c86a70d4a0f1c6d75499a93210441fd90f0a93343b41fe9102a92f525c20483f121e1525e86e83fd21cd525687592e387e24382617c02900324b8a473ca11185d20a647d882911cd26562e48994a633521420689b501de03ac298856f263125ce35286f10ca625caa49c5c50de15246443882ca91f09444485485936a5214a43c51709fe2662a42c073136601b48e78eae937b195c05d8454936726d41f983f507d6270c36388650ffe26cc4c1854d239a265a4d9c9b3136a0fcc243897307d60fdc03691cf137a3a92a40c36b03e126f61dc8636936726d44e183f507e61b1c436882b10ca20c4243897307d60fdc0368ea929020ee44d985770dd216d42cb89bca90301b41fa83f307ee3b044da8528a8ff0e0c20c547780e201b4732806f1c661beca34545d90ca49ce3d2830ca39f26d4298488980da025404d88891bea110474550699b7e3a2271fc07300da3a241fa8e92936b03ac71f89b49f8f005400293aa9f7701cc037806d1c6e0fd47164fad8d6e473a7d1c04101020ebc3e787348b7f193c2df4f3588063fb271fc89f117938ee0368e8691c301cc47083f708063df2470c07300da384c1f58e10913f227c47086d31c7e38ec79a895907ee100c039806f1fb643740bd84db1ed93cd6470899702d6227c369806f00da389a71dc52b113d05960b381650e3536fe1fb840321b926de9d780ac91c31c4444f8e3f00de01b44708f35136e0fdc1fa8e371c7626dc1fb806d07ea01c473386cd0032009c6df89a90462395c12783711d0536fe03689b707ea01c41fb90691ccd26de366807300e201b400c80271f4639847598dbf0c3a094c7288231135226da6dfc06d00e601bc6df8e2c9f4701cc037840f00fa38ec7fe4f358d6e1b5a761c3f707ea3b0a4a8c3f721dd2386037806d1e6a1c4435180ed01ba01c400c802711c225447e38e2104c2097c7de8fad05ea08c44a9c6550de1254648e806f00da006401388e1047a254c35c89a912a208c410f8fbb04b2387a44fd4770e22227c4dfc6b70da9227e47a945d205e01c4037889f137e49cc79a8fc4937f23d4a3b89bf205e01c400c80271f4608c4a3f903106e2096c835547f84a209541b89040a8ef0c7c7d149bfa8ba40bc07580dd24721adc38486d503e201bc0368e331c7601c40368e6500de38cc00c8027137e08c472a824f1cfe0da4a34c3151d355176036902f1c7e1a8c06e807300e201bc0148019004e48e435b87090daa26eca2e8e331d5e39941f58ea51c7649cc11883c51caa093c73f836923e61bc432b936aa8bb01cc038806f07ee3fe4846836b268b0c54886531980e601b475f83f7226549ce3159068a44f13ac7d651e980e601c40368e61231340b412d9066a1a701cc038806d07e610347305095a62e0c324dfc62b137d41a611e89b6a0bf093c1288e7e9ddf233c1864e3f9dde0c7c71f503784aa06047a350159c4a05f47054eef9dde01c480a902f131a424280ad015205f40bc81b898f0a32251281bc5030a0e2532817c8b3113e13fc45550159dde03bc06e806d202a128c75c50159c7e3bbc4c6806f1ffe38ec12a837121a140469be90d29d6301cc037806d1d7e) (ReplayFast.packedGroup 6 0x40b42518db98b121bc2445c58300e601b444584db134f38347b683f71ee1222e2c1888b1f423dc2445c88b003201b401283f702be3832445c58300e63e847b646d18d5a47da2c1c3d10ab201c4037806d0b0636e494089a711161b447198e65062a3a6c6ee870b0b21377607580dd29011b466ee88950ab2139c368902e9bbb01cc03688730ab201bc7568eaf1c5a3acc2b984e9131e1b462c886d113321474455488b80e601bc4458f931bba10347fb90c909d252aa6eec0731f0a3e4c2ac806f004e44ac8658ff90806040c22e82b9038a444ca4d8f8b007e3e6c07580dd00e6018c2c8871303d206a40db8f23012a0a3495a488ba5021564038806f004e119c30683f107fa0fec1fb9119212237947ff8de121a2526c0e284ed02020954a5c905b111601d40fb949d12f616441e786d1024936e60378e03131a36e41f883fb1bb237749b28ff09bbb0f4488a8db987a201cc038806f1b724234a528fc09b73380c4c6807300de37746dc8ff9080e4d947f64ddd87a2160c0398ddd294a432a6eec3d1038a380c4c680ef01da03740398063004e0ae445e817f1bba45fc81691132362528c24f939f1e464494231827b274e52fe14390aea97b1b0c901830ea973119c03181c509da222c001c10104aa0ae441692310e66000c03f54ab84aa23a2a54c4e911d1380e1e8807300de01b47018eaf222a38ca701c3d100e601bc0368e031c5a529627489969c07139c4cb4dafa22a380a2c1c0ef01da0374039806d0b06269c6d78e131b32385c1f68e1126fa40b47c4d177094536be2c189a701da3e241f883fb1b5e3e0c4c6937d205a45da7c4c3d100e601bc79d94a91f113e4627488aa934f01cc4d38f911f1210347c34f9187f60fdc7c849a780e601b44d38e128b070f4407780dd00e601b42c19281294a3a247478d9f07da3a1c9b284a2a94b4a0407780dd00e601bc25194a521da3f6ca54c4e902fe22aaa52d28107e20fec6ec90e326cb40b48bf528180e652f491fd23f07f60fdc87d523fa1da1034875489580e601b43068873112a0fcc75e458387a2160c1b988c4a22b13b44cb5011a022444c2089116a023101c20491348b0752942c14ddb9bba101c6eb4da387e20ff41fd9120926f376c2018dd68b0715642c1460d87f6183244ac07300da21cc760460d87ee0ff48a145838de203bc07680eb01ba0dc40f8859126ca195c17b43d181da183449b83d11b460fdc1fd88950b06461487d458387e20fec2c18e199bb203bc07680dd2022127a44ac3d11b463864306893711293ca60ff84b29bc7193c11083131bbf233c2de489587e20fec6ec85831bbe22526ecd4ad1bb1377e1fd83f10de240b42c2911e912b0fec1fe83f107ee01c403780630052006401391432122378c88c8fff21a21bc4a4d810104aa171482d83c5007e10a432b844b1e520a3444a94b69b473864306893707a2160c039806f004e377c7c28f931b46101c20691111fee526c0bf948f20a9368e7c980731f0a03b403780630052006401390ed1ff244ac6ee84030206444ca4d9057007e1bc42e29185078a432c214944f0cae112c15c91251e4611646d150d3857e48fa816c0ef01ba434a6efc3d10c1a24dc2c28ddea023455417a4efb9d5604040398071205a3bec01f828d10aa4a0403f4eab85be09548f44ddf8b0603bc06e80732266377c203840d222a52a489648f5a02245022c1c58307ee0fec2c3858f2281160e03988f521da43bc206858321d523d6387871306410f4649b860d1c3201cc0368027297221cca5e83d11d5e3e4c7568eb307fe3a7ca4d8e511d561c4c46288f51cf13aae0368073004e526c728806f1c5a368475680ed00c600a400c86f10b8a46141e28e790852513c2258657020a0ae47558dfb08b201146d1c28d121f225464743d1a97a01cc0368873295603b4038806f00c600a400c8027121e36947198e651d723b041f58ea5293639540fb85870de217148c283c51cfe10a42258657020a0ae41278dff008a0a341e88895912a05a4484490fa97a01cc0368873295601bc1f983ed1c623af475184eb0b0e01b46d180ed0052006401386f10b8a46141e28e7d0896195c484890f1bf952f6039806d1d123a3c1f98e8ca9770a3492554b98c1a24dc2c294aaa96f0ae40fb828d07a3323c05783d10e8652d63c4824091eb093c47a54b3849e25ea72cc07100da0ae415b8e58a96351bc46454af850e0a3472454ad8052006435386a5078d52ae7588996a9531bc4869c445093d24de306858b21a63864036893729523aec1f58fa11d4d52a62c0860c9cdb116c0368063295239b404c82bf105a1cfc31b80ef01ba01b401480190ca619542e380c10842393c6fc8ea1051210b405754a981da009c13d86550c6d529601280192949529e01280192416057aa52c6a702bd24de8698e1900e601b4756893708023e8474f4937926e434c03680731d123acc369806f1c5a13d44e186ad0d82218c40484ef095a05ac4574937a1a601b40398e891d661b4c4cc90d300da01cc7448eb30da601c4730806f1c5a13d418b83150d823a5c43287a5124a0c8c8dc8353126d224e2a38892a1a7183403990d308060fc42c585812259528e07780dd0876127a869ce1921a6183246fc8df237152860148019078e194c1e1511b8b16446a7d0c4db1f41521e24f93258ca6)) (q (ReplayFast.packedGroup 6 0x20b4241845911423bec2209088920b01cc0378fb5062a413a457c56700e6323c6d98071211626b486445639b6601cc0388063120a05ec08e888512220dac4dd85811306103c84590c9225a0ae4080924d038a1ccc3af882d02e2158c457498382f601cc0388063211e44bc86791390572040c92681c526f12446482807300e224448478315221d24460398071081e422c18a910a920b01cc0378ff7081e3ff2470c56700e623848088c8f1bad23862b3800311c224140bd88bc920b01cc0378f351fed23866d98073027a03bc07680dd004e323c9d284e51bb6238424f86530cae09ec4cb8983122224141d484f92225260e039898309f252fc791488d83ca22326edc98d00e6376c8bb8ddc9bb71a9c9ae8dda9bf701cc038806f1ff24d148464ddd80e637746ed8df9a2fe26326eec58b1375375e6eb8403081244ba6ebd111081e445a6e4c0ed01ba00a400c82f70cae19541e24db580e63e1481690109b670dc44624db19f0a111c8084da1a72e26ea6cec4bd02a1267e0398071133e41ca6ccceab00e647a43c9c251207d159e039806d00063a243c985669327037400c829d017924de04c81ff0e31159e2b389bb00da01cc0378e2d06d63a5c03883151cc1159e039806d126e3abc2c5856713260794194499380e201cc0368e6100de38b407580dd03d20dac4bbc3151d2d24de036807300de38b40be88aa90a3010c0d581508f2701b4039806f1c5a05ac45e456780da01cc2c68da10da6149c2ff94a10de1049e2e680758d26138a001c0ef01ba049c2518075000601cc03685671d123a1c1f58e8c8acf000c03a85670bff01cc03685831d3e3ab42008eb28b07222c75483eb1d79159e2c1812725e50f466fe83eb1bf1049e03a80030b060f4407680eb00e601bc03680630ae2049c49b87930ace3a7c7168e130b160714756879d08ba37ec04a80ff0862461473c82b90e4d159e3c980eb00de01b42b38e111c560714276858b272e222c751879d0bfe3aa46fc80ff1cda011472785c70c6d159e2c583eb08ce1e4c2b880ed01d601b40318851116e0714276879d1bfa461473e8977104a159a4bbc095057203f43aa493780ea000c2c1807300da3a2474383eb0b163a32470c0ef01ba112424f429f85720a7a45bc06f00da38ac1f58e3091170fd445b485180da238470a479380da009400c86a702be36622ffc06d0d461b4c38785271d5225dc1d483a313264c144b3429f857e39a2093c0750006160c039807100da398472e8e5f07d60fbc7318e670b121b4c03680711b3a0a7a03ac58300e601c403a888b0806102409390732116372484786d325e6162414fcdb30de1049e03a8583024e0a7c2ff858900e6529c6d886f08bff263414fc1271116102420180750006160c03990eb126e44bc369832922ee14c2093c88b0812100c03a858300e6009c2ff8db5024e07fc0fb829f0f2642b44289054853f03b403980272162416414f827a9b6b01cc7c38f8d0f271b4c6d945ff9116100c001858300e6323ca4a41279116102420180750b0601cc0938c8f225d049e2c1888b080601d41e8855901de01cc03780290da6049c6d98ff72192071408082550f26221c31b85d712f6194c23184210bfd36ce07780dd290d36be14680ae991f162c4c6479381de03b407580dd00e600a400c80270c5a194c32a849f084219ac13d80c1224644c485687931e41222e03a80030b060f44039806f21ba3df46eb8fed038a222c888810308ba103c88b86d3191e16343788db300e601c484181272186095415c8daf265e09026d9c07300e2420c01381ff03ee42ac8298851853e21426d7c07300e2420c15c80630f1248843ec9465012a42ac78e82a1242d1e4e31e8792991f01cc888840f25e6445a445c0ef01ba222c25149738b461732445c58b0b0501d61fb83f107a2000c2c1911500e9159627688aa824b1594412876880eb03bc06e806f254a3fba001c5830052006400183c309b60f446ee80ef01ba01bc03a83f7093e445479f40758b060064014800300da0f0c26d8ddd07a201bc6d740038b06009400c92111bba52b42c1897300ea000c09283fd255e3e52092c06d0b163852001c3d11bba160c445897300ea0494276839b09ea1844369800308261f84435823f8d8e2662001c58311161b4c1e88ddd12e601d409284ed038a119ca5684f500e23da411f8c8f088e11047ab8db51b663d947c7809b0706000a647c58b1db508fea568467085204940e286d31ed2162c6478f64824b52b403792af1e7d01d64b98ddd07a201bc03a84ed131a3cfa03ac97307a23774233888b295a160c27a807100de380c1fe8e0d0da6263479f8f571b6a36cc0e28f6d1db611042258f8f07063d2c7b2809b00070ae412a810107fa018c00187d900ea490c092823f07b93db6a56898d0da610a46478f651ed3049c7a5c8c506e70dcc3784c8f81f600ec0388f5700c600640138255057252dc6478f4b05063cee2e4822e9c1b03bc06e91d29c0701b407780dd1ed125ce6ee888b0b0601b41fb83f51c36380c1dc8429233e16344b947278e4e124a701cddd07ee222c1fa806d1c364cd42c14ddd9116160c0398ddd1c063e1c039806d1c26103c7c686d300de3cec0388f55062a0c8c1b58f789c073e842c14de184d632826eec583131a52b4957488ba95a160c07780dd1116) (q (ReplayFast.packedGroup 6 0x1c403681f3000605ec72e8c8f1d1a0c5c72681f71c7e1ddc01480190f061e041e285c504491e0e0f9800303ca23440a289248f0307cc001817b0852222408e807901d60374036806303d606a4112844b087e37d474580ff015a0d961c192b0862f01b40f9800302f60c5c6fa80950eee01c472e84f500f203ac06e80630052006422d83f51c7e03fc2e48c2f078a10a43c089bb03d2160429381a91d2224f44cc80ad038a1b1c39f886f105a1f2415c82c506c91e0600c802903e6000c0bd8e3f0b920f140138f3d044b01c403681f3000605ec72e8d9f044a1bc218bc07100da07cc001817b1cba367c07580dd062d1dde038806d03e6000c0bd8e5d1b3e03ac06e8043009601246fa8e871c9a0c5e92986f10b1a07c4112c36f062a3a120f9c06d03e601bc71380790aca07cc0368079044a3a341f58e871c7e0fd494084f51d2216044d989b5135e01b4748806f1c4e01c472e8073062a0c5c74286c110ca1bf437d88311d2a178c4d289a30c1d089607780dd094607cc03c806d0b1616147478e9109ce22aa0f9c1f300f622420f9c07907fa0fdc039807103e60894a4a907721fe4a844ca9048844b000c0f9807907e203bc07680dd00e208946e590712542493482290b305ea4df41528f88844b000c01e81f300fe08942b1899511cd158e81694ad01de03b406e8f8926f9120e21c849e844b01cc647949883e701e41fe83f7000600f407780ed01ba01cc038806f00c6009c39a874103e6525ca4c907d1fc643fc2c5811d093a10a421c844721f23c6c1c180af126e0a0c13d90a883e71ccc3af873500f20fdc001807100de089424192811fbe41dc08e831521ae158c0f9858104f243f20f9c00300f20fdc0378fdf023a52b49128741007a00a400c877707860f1425e85c503e605423bbc429087e110478b80ad03e706a40f9856786de1bc22b1c00300f20fdc0378fdf023a01c483b8735244a1ccc01e80630052006487a809b0706518449b9049214a30bc2e484bd078a05440d489931e821142241c07907f603bc06e806f09064a947f0448380f20fec07780dd254a01e44c685850aca440213cc1c509da05c2112c07907ee0fc41fd90e321c2162c03c83f107ee2634870407981de0374039856700f2089413c8dbf090509e6112856700e601e407780dd04f243c42078483a54a43aa13cc225000601bc03980791fb6159c0bd807120e600640138c8f21d6040c13c873325425034823427980f2159c03780731fb6089464790eb020609e42c090ef038a1174241858d1b9a158c85a836d1b921bc22b1c07300e241cc03182550572524213cc56700f201cc001806f1fb605ec1128c8f21d6040c038907300c609e487781c508ba158c85a899f05724934a4887328ac701e424180ed01ba4d82241c06f00e63f6c0389073062a435213cc07900e601bc7ed8225191e43ac30884f500e241cc2ac89b5263226bc13c831500e642d486a836d12820d943e286c684f3159c0398079044a323c8758559263201c44759072844b159c001806f00e601e47ed817b247e43b44c685851f2243ba03cc567000603bc06e807300de00a400c8db311c201e4112942f21963f4c20684112192433c13c849d078a16142e490cd1b3252a213cc07304463c2c07d807120ce10a413c87352542265481f427981f601cc0378fd300e2419c01e80250e8202b40578995035206ac81f901705124274a2a83152181089603c88e1295a000c2b3803d04f205ec08e82250906088c7c9924d0e6a48942b1844b0de20dd491e456381ba00a400c80bf078606a46ce448380e603bc06e8db11f0a36d48bf849c844b09e40bd810101de03ac06e807300e2018c1128f850ac645bc3bb8411211e44a415c924d0e661cd43a08315221e0dac9b4848322711dde0bd810101de03ac06e807300e2018c8468dfb224a0ae4926836b0e661cd43a09369090644ca2b1cf2708223c8a112c27902f604046d9803d00e6158c7c98255249a1cd43a08781132a3e2c1128f21081a3c8a112c1f7005200643bb828d085208942d783c48ac703bc06e849f0ac626546cc4563887210a40bd8101007a01fc39987350e82265477d82b90eee46542b1477780e6009c05680af035636bc1418287120a402c8ed90348ac701cc0318f251e3e120e0e2945a84f3040401e807300e201bc00c80271f823fe412a840d030210447fb807f1ffa1cd43a082231dd6481c21480af05060a3479d8fb4844752b407791b080f32384a5680030ace36cc039806f191e158c36989951b32120c0bd80791fee3f4c7da88a11fce088c77588af04f206cc08f8fa6844701bc039807102f63f0401e80dd00c6025414687770352051497b82231ff61e0c22e94568eef0ae48d0835f064109e6037807300e23f0415c94ad191e3fdc06e8063003222bc0d982791f4e1ddc3ba8097037e1e8406c845905ca3fd41418441018122be07580dd003207a40f580bf089645da13cc06f00e601c47e082b901de03b40318027035206cc7d38097037e4d6c0c88fcd0656248c13c8ff505060a8422c921d06be3682450c6d32525221622583c48907159c0018db300e6238464785630da601bc4578483135a3f4c18a92932181120e0398c8f0ac626543698db3007a01c4833806f00e601c47e08103110a018c6cc807f0e664a4c84082bb0386) (ReplayFast.packedGroup 6 0x3ffc4c6800300c601e400c83fb00de0fdc7ff83f11fe240b46de917e803301bc03680711c6638841f983ed07f238c47158e37205a158c712898d003238d427389951c3e093c474401980de01b46cd917c800701bc036806303e601e407580dd00e200a400c800301de366c7108c8f0eee26ec0f582231c620d7c1b881a91f7638944ca8e1f0de246fc2e288851bd503be03780ef01ba00a400c83f107ee0ff4112823f093a088c80083c50eee524a11fc0ef01ba128c1f8823f044a088c2258780847f03bc06e84a307e208941fe83f700de03ac06e807104463f0c8008eed132a26ec0f586d31ed23edc1af81a9237e3f52001c58b0005089603794ad1b6d000e031800300de01b47188fbb00f2088c11289951c3d0896037806300da000c71881f300f2088ca568fbb0da63da471283f500e2388427a824f112223ec47486ad0d8221b43b68188800701e4031822300de07cc001803d07ee0ff480086d300de01c47e194ad005200644ca858d1f6e09440fb8db31faa040415c86f10b8a0f1431684290896175c77682410f1636ba111c06f116e0fc41fb8fee80c701e41118063044a0fc41fb829f0b0208fc88d429fa39e088a11fc003044a05ec2b28078844b018c11181f300f208fc112806d0a5e1a9c2c5858108260fac75384ed053e262c1f580ef01ba01b4014801912ce1084750842d0a720f44720857b836602fa209c58101de03ac0368029004a3aec75184ed13160a7c4b384211d6a14e42178e4307a206cc0d0429f8bfe4c949cb423f8a62089603686d3191e160a031c1f304460894369806309ea01e40018c8f132a08fc01e817b08260a7c2528828882705ec0388581115613b4849948f20b908fe0f982250446323c369861100c60e6c27a807900da104c3f0886b0af6160475d84ed047d15eea568c8f132a01b472980711cc61b4c07580dd005200643bb89bb03d61bc47b4835f0352171473e91bf078a112c6fe43178a8e12ac265429f89ea047445985330af612f42be831704f10896031822303e601e400188bd02f6089414f806d0f06163c81685310b02445475d47838b1a1dda2c7d4ad0de108960148019078e08944d486cd0a5d0896038806d044a163c2ee8c8f1cc5163e4bf814912550a7e29389b4844b01b46478ebc82cf07dca59406380f20fd41fb81f300c6059ca5680dd00da00a400c89bb0eee08941e286f10b8a19540608e00844b0daca56807100da1bc42258def062a37da0b3c06300f20fd41fb94ad044607cc036858d02ce089470088af089607946d04225a95a1b4c37885c50c6d059e111858d00f20fd41fb94ad00da00a400c83c5044a059c700422581ba006445780c103ca19546d04167805200641e294ad2925018e03c8223000604740f980430b1e059ca568029003216342c08063078a524c1fa83f700da3adc761842d09da259a031c58101fe029404a83f508b60fdc24080ed00e201b403180270852114432b827b044a399c75b8e731d860e0c15f8937038a4a22112c09501da01c40368063132a46143c18e5b1d0239ec734829f038a0e0c112478380da018c72c94af121d059ea5680290032009c4dd877706e21bc445e8783078a10a432b9301266a03fc1fa83f700e201b40318e671d06059c72b478381fe0fd41fb807100da018c2e285cb1cce3adc7418e57085a059a3c0c6f10eef0dd44dd4167849e059ca5b458f805203bc213448da83615f2244c22b0ba5089649b9288844701e411283f707f6088c00181f3091236cc868448980e242440bd89ac8447122403c822507f60fc46ec800302f604742c2858f22de088c8169177115613b4246458f891216142c78003044a05ec03c83f107f601c4843911f1c3252e4863448d80f20ff41fb8003007a0fec0768071228a425c795913d11ea02541c1924d0e6651844ca9060891303bc06e84a300f208941fb83fb01de03ac24484ed0ade4502244c003044a05ec45543178aa24d3c3b04225844a3eac03c42258006089403687811d7201e40388e65062a3a6c24483eb1d4a1c2c2c894770dfa04f40398e6f062e183ca50869309bd12260f980790f021234001811d044a01b475c845b0eee0fac75280ef01d603740f7878309121f1491884ed23263ac23e2c06d0f023ae40e2816f290a263a246c07100da399407682b9230a39fa244c06d1b4a123424480ff020a25b46ff8e7f08963d2a3c1c095012e37fc0d98e448eef01c403687771cc91e06112807901de0374251806d0b0a159475f422580da01e4001813d01d603741128ea507d63ae43c081f10b0a139475f84ed1f391e0609e898d09ca2232112c06d00e239940f980eb01ba08943bb81f0844b07cc03680711cca08943bbc36b28d1089603c806d000607cc1128eb908b622540388e6501da03ac06e8063005200640f481a9062e46142e28e7f078a0ae408284290896265c6ff8169012a010c922431780f201b46d286f10b0e445475f422580da36948168df883e7000c03681f3044a0c5c0bd817d1d1d0c5e112807900de01b471383fb1fc1089600181f300da01e403782251c4e0fdc6478f9e844b000c0f9807901d60374036817b062e08942768e910b0207c444f8530862f01b403c8e3b07d6323c746422580da07cc001817b1b3e323c7468e3f044a26ec2c686f1294217142938636844b))))) (q (q (q (ReplayFast.packedGroup 6 0x9ea6cfc69b1b3d418617f88eca0bb05ac1108fb2a0b31a6c9de4575890e15d2651d07704aa3a3264acc93192a15246514c938a8a153c6495053827a3cba827c69b27894116205840507f24442816d26523ed405e42b91e510660c447fe85baa023456c360500b80ba0f125f4cbe904362dea6cfcefb10ae19dc6cf4b7984362de27ffcf85121d3ff61cd813d09c53fee46b83129bdf0bfc6f74d0f9a1e153c2a88ae29537155c54d4d0f9a1e155c5804abd9ff630842ab8abc9ff7153c2a88ab49fef017c02d84e29fdf1a847954db59b6a09ea7f6c4ad17893f9e3d8886506321b0c11b86110c113bb62a28eec8e5b1cb43614fd58c8e50f446c4fd385be0d9a7e6c4ad1a513f1e2558fc38952353a588c221043e2c4275aceb50d813eee8d388d89f6f05242664db58b4e36d27dac3ab1ef13eae32588769f4f062c7d0c26706853e7e2558f789f3b0bfc42c93da9f3708748ae4f978a8e15346224d058a8e154c2a68d049bf305246fc4f95804202327c9c03104f53e4608480bc9f1b099c70144d3a00e134a7c5c2ff26853e2617f86b30e513e1e2ea85cf077a4f8258bc21f162d3e1646783129efb1f2493d4f798d3e4fba7a0c69f1e8221da7b6c14913953da61108ebf9d7e451a7b2c22105fe51748fb4f4ba3ee219441887a5121e13241894f41900a224279fd00711213cf635b86fe9e3b1aac78e40c580ae031279dc2211e730bfc1864f3589521332466c39511992ef63238bbc971f192c3248b8e9e574fc43754bbf9e56193c3268bbe9e572fc43288d16977b192c3248bbc886f21dc3f884369e4f14340a58df89e4b233c1884f2385be0ab26fcc8d51bf13c8690186c09e3f1a448e24f1d8c261b0a77dc6a1277937663248dd8915f22bc3814eed85fe12b48b0494d80062532775c6df0b2e191c761d1a70b6d3afe17f945c9d7710e423684dd096e109a75bc50514813ad6432881b19353ac623684a29a9735b42808d4a9d571b3c2984ea78c1a47da750c0a31956137426f83891d2f055401b4e858c3e3062741c42708da1152740ce811cdf39bc671851b14853a066788d8709fe359a252c577094a1b0273dc3bb27ad39ce27a93e29cdf145c2828d549cdb0d246d14e598e1226fa727c00312c125560018954932f1ab44cb4e43806200cc14080f5084d390640d93e49c7f00cc010815e9c7706e471ac13d061d38661a383189c2b05241874e118d461c3c3784e0da50e47da701c64727713666432886d0ffe20ac9e948bd8e16236a41bc70d0dfd19be40288368cdb22f4336866f0c86207c2a148bd90ea36648f688bc9c031aec30742118422080c2e74dff8a1a13ec6aa4dfd89f6144466a4dfb89f631026fcd1f7135b21943d287ff135937de10a839b0ba537bea2e86c69bd718ac2d18dea92e718ac4b94deb8d7218126eec7a30619376e0b591f0935f143c4d74dd98b36366265fc5010a2e32fa306c8e510c917fe2ff860c9b9b12ac9db91ef0995372e082874a9b6312a46d846c5828e1b126e4c021046136f635193f89b6f03c40f8472fa7861cbc92f4db58406174a6d9c3a9239936c60a586ad27cd36be02f84549b4b3e5c8a34807900e1eb44644da3a7a2451a114c2290ba53686585814b1a89367e8f2830e9b3b1a6c34f8c369b37072407b4d998dbe4faa48ec003123930be16582f89803134c570d0050625250e0018942934b1a744d24aaf84120b4c14049bf8d6e1c0a4d9c50b0a1a13dc66b49af8a1613dc51d49a58dbe191c4d249ad899a1a0c18749a58b2e4faa4d1d2690d8d267e37186df18012666285850d1835265e28093bc932b316c3238c5e93270ea448e401185760042453c51b114d263e01e8f38931b017c97c4723837e1c8a3c8c0990f21054e0258152920f03f4483498b820a0ba24c1c06928ad17ee23e85fa8e57040c395478389021e0a428c11f10a125fe0228dae91170ff4445496d9b464042486c1c11219259e309943e928303fc9a3493f8232511249ec2cf28a524de07f937284db0b04136487d80d621f243dc03b10f524ae10582488acb11642b24223859a088a492c1d3034124461689184921f191ca1d49058a9a4fea47dc1cf26c523d6086931090ab03ec42a48eb8d3645a214fc1d3053d23a638489be91cf074c8a648e18e1247ca468c5e30e2d22f633f8542916f025c04c93c2916711fc16b80f6915f1a4419e48ab84420a4a44fc62b0c0e181416c847b265a174444ac201245522460a4948c911b0b341254153898e054a444c031003a08c2442c201049121ce186868309950f661be83d8909f11e416b866a8e2f3f1c38b48298e161c0a3e2c5470f891f863f08d8d0c9a34723f0c6490c8e34623e2c5550aa62b823c9c9cf139614444ed478b950a29441d58a5e8f070fdc6eb45ff8bfe21ca3c0c11105f11dde1a18297239118362ff8ebd109e3b022ffc60d1f090f4601d83d0820f041c9d145ab8a9648122c7c6990716160e2d580368acb0dfc21584188ac717c44974413841247621e8c0fb283a01fa14fc139034d08fe8c482550f250896087808e844717cc1254173826205ca0f9c1f304462a9410f8aae8447086c10e8abe83e72a4454e8221152503be27e85030a1234e203cc08f2316038c01091ae80db19342da406385fe458200cc5e3127d000e037807900c6000c00c83fb07ee) (ReplayFast.packedGroup 6 0x1bd488a881d20b144a688a881d22514a0629e92078316481a89ecc2318ae310c2818a16a253424ca1a8c56a22b1b8436f8c4a9d033a045028503181d3a0628c84ff14150d3e6208c25189a0d3c62f4d7181da09ea611cc55145b146c2808a0a93532cd43128c18836b474c8f486530d261a5c25b93e9239206d474147bb8ca2308a37ac54f0a8a307a2e1c6f5077e0edc35287bb0e121adc37885c50b8623a4899869909b6473c18489272352338c8c989a91e791eee3dd8e810dea0ee440e8531145a445409e9129250e35c489e523f867e0d0405089b4a47b28042818bdaa25304f48948d71027a207489e52078ab2368a89ed21122730bfc8fc5129903a443c6cf4a2d945a32c2892c09f01420d024d4c0ed135219aa88ac3530e1a137c3479205205f1c0478fc47f23253a0637a83bf076e1a941af8e810e121adc37885c511d244cc26d91cf124e26ec6714e818dea0efc1db83b90f760d7c74b881d0d4214c4892902f1d0226d436f92871ae21bac43a87ad23da44a488a84df094e3c7c89c923ca25329dc2818d4e9e3f0d7c78f512586be0c8c2988e97103a1a846e9910f0dd621d43d691ed2202393c4da8ce300624a3c88a8fe106be137c2538c9521b23c7e91f835b250132561a38315067a104c83c47bb8dea0ee440e87bb0dbe362464e86af19293a5e06d80e503e1338e4da8037194b066c8444c9d993a142428e8ccc993b28fc2828a64992b44a477d495980062562649c6e11af126d61838309006d249e04f93908f77338c6c346f58f761bd435b89b5124e473c8c984e302ae0554074847708f646a474b83988deb249c37a8c9c99230d0419f80a10d224492493c7bb240e07641a989270add1bd63dd93d90e121bd490391e88f771eec3528c9109c604f40aa8157192a3c7c35b8e591e7a48148e7834706b244f434c82fd103a1e9c6498ca523f31a848fc47a78f4e0c3a8ecc6e10dbe29ca78fcc951922327640e8c9c9b473c7c9024c9d89c604f426e84f505fe1a841878c9d0f5a4794338886f10ae451c6b84c9d8d420c3c47691e51ae2484442b4c95992213749ec87090a6132463dd84a70d1e1a4c90291d9192a0d1c1ac835b1b463cf45f484d724e6062c40e86a12526324c65386e110ea47b493f85431922105c64e529386c61f0c3d28f39042a174431589270cd549363e183629b4747646d18d710d422074908885723ca0bfc187813d23a5368e347920523b21eec6d18a2da49a140428d8a2c9b4732541a38da3250f140428d8a6aa503062c939c1b9021207c2926c81d0d42324c3578ca52779325634b868f192948fe6cb8d7d247b454c93f8d02a4231b8436f8d7a994b1b8436f8ca4a3e321bc9e351d9896e1a5c349865327b24fa438491c923b23a0e7418452a3df0b2c13d51e183a6446a3ddc7bb23c2138c09e881d0d42361436f82ff061e1eb489486eaa27b16942d191a90cd5325689e87068f77478434984a7192a20746c48d8522521eea5f4c70928591eee17f86df0d421bac3dd87ad061a08542e8862b17d144a68948d6ea3c332549ec87091b114496386835323ce0d047f3c2d70e0132568928c950d42129c8f0881d240e0d1c0ec86fd0ade11ec8f784f509ca04f467186df05fe1abc18787a30f5a1e94394886f1fce166c6a9914f14f547be40e91ef23e1481e34b868f067a0cfc0e9856f01ea11fc6da86ed0e0147be36f86a1068e0d4c8f751e18d2e1a4c32993d927d21bd48e4833d03a636d407a856e992b3254892c4e3027a137427a8da49bdf0cf48f08698992b37bc40e86a10d1e481490384e5027a338c36f82ff0d5e0c3c3d687a510de1bac3e19125192a1bb49e48702a40f1af4298513d867a0b5c89e52058e1a0d4c38151f390ea47b48a951f18d4234446b686e10a9250ca8f7c6af1b4632549de513d8d2e1a3c381833d0dda36d2671cd111ada338c6aa85490dc244f26f7c6bd1bde47a629884dc9bdf194c35e86930d2e4fa48e48def08a647660da91d38a6213926f7c6970ca61a4c9f491c90b9a184410a84b7084e11b422a81b509ca13d46f751cf8d4a0c1c2d386989c83156c7208c9aa34f1abc827481d903a19243258bc0a343121c66e519f8a2e332a8c4cd790c962f8a8becd970c962fea8b4d1690c92192c5e1516997f2194468f46db8c561b6a8a0c81d0c92342a71ac4a70d0638d289ec6ad0a0a3bea89cc18b067d44ce34784d50da93a5e34985a70b4a3a5c271513184360c32896c4a709b944a62a48d12a24b47dc36184f50c224fda303c60b0c0e448e23e91aea23f102c219511b81e207648f35115827a2322887c54f0a8a342a71ace3509c508ae103822a90a71a8442b885d23ca1e641888293014a214a885c21b1e7144063578efa9f3f1b847cf50e390961f0c1b350dd8d76163a68ec037060e163a40ecd1d0ca22fda405c7a51015203640e880d23bd3cf63848f3ca1af36343278bf6a1ab1ab477d4d9f9b3e19c433e88eca19b4574432868124e5431e33b8eeea183015405e460d8c1a1b1a85ac2211e55364e6c78bf919e2364c110864f0c2a3ce446793fca167140428b8cd2a163193c7f750178442405a856c221043e2c6a855cf3b17c935c66b885490a8a34526b8cd710a9e3432852c1b506813fbe1108feea12f088410f8b22a12730842a48c44a1130d0c19f908185aa)) (q (ReplayFast.packedGroup 6 0xbfc8a0c22122533bbc45c511f8e121a8c378864501d644546038c5b18322854626869d1b6b14642a2884b05161f0c6da4c9399262d3288dc6e10dbe35e2851c6e10dbe35d2803c85d0b2e520a7d5c7a50ed53e368b1927e9efb1c24470847f137d3cfe8ef89ee9dd711dc2b74dff88f223342134df780e64c0a2bcc2210af1376610d8b809b9b05ac0c44db58ab24f244df4c1784422f8a5d8cbb1216a305a6b6c3a91f3d34fe0a491389a73105c1d583171b9a200c0c588471f1a0d0a5f4c6b717d134d61d58db4977f0bfc25692c2977b2ef45df480d895a2032695d089068600c4695480d8ab6203493f4d2f87260fa2695c0350976083a684c69d1dd519be33785bc9a0b0b5c13d4cf78292401a666c05502bd30ce16d8914873b30cc66684fd147d06d636f8faa81d706d49ec870901d50d3e35693ba836b06d41ce8c5502860d3c61a489f8b46227a671c65b0ab23cf21a7c69f222a207443a91ed069d336e07a82d7014d332623f856e814f1c340534cbf826a4a3a659c6bb0e01324e7be86ea992311dc2114c57a44a1f5a619c4f90a262992616c01f22950e7607591e107391c5669384ff198d0e76075870927b21c540da839d176d30862ac83471cb12ede18f8fac971f03044ddc0590371261e256855b23bd210620b91530a8219fc2ac863f0743196c79e439d828618ac40e86a113761b7c37587ad073a2f8c17f8986873b0e7464c8c97074232321cec6a10dbe1bac3d68b8f082e2edc4208bcb073a2eca5dbcd3f19da0e76255839c9083105c35086df10ea210443b88210dd61eb42cd8dd90c7e196c79e88e10ab20d1c29e916b0d060a141864b8f9782442c5ae49bb9926207435086eb0f5a2fdc8858b88930f44c45bb49858a8a34c24b1c031006a12ea3f7c1491e7d1c56075870927b2338c35081b51b0a1b7c3f786eb0f5a2fb417f87148fdf4f643f7495f829247e24a7cc3318521b7c4cb47f1a2921fc24a5c3531921234e23b842090a30e8c8e647f190a235023f7cd370aa6344a38ac30d04362dfa336c7150f9a0eba2aec2150867168c2e843bd8d5a4f321d3c5590e05053608f8d6c8287341465940eb81d6050c3dd81b5077a0e9c37a8433184e306c61b8c4f18c212ac20b814c8a1714f490385428867050c07581b5074e1bd43dd83bd222a3674a1943a7877a30846098c57185a19b4622414381d6050a1d0c4ab082e0e76285814d8746121c0a684ca8323105c9409152829b10cc3f7880282870cac0d4839d074e341435087f122d248440a18cdf1a1a142c243848c828745a435086eb0f5a21dc4108805036a06a469080ef09561a8419584cd1f3e050c0a683a30742258c4af8bb519e2459c8a9855d03221dcc38e82171e711fc668286a10a1a1fc48a08cdb051d214636f91008fe3143437087f10c8a1abc6fb47f18dc21434880466d874610d635790a2874f36246848d050d42338c37587ad10ee208469785111bfe32e466c8baf1296253c20b82ff0d5e12ac9db91f9061a459c8b0811f029a085c0e085a11ad90e760da8b8f176e32cc4dd86a110ee1fc465f8d331992350c4c28bcd130e33fc17f8487082e234c21a83a7073a33dc28c86a10dd61eb48fc830d042e0a24336811f263e214267bccb30d4226ec2464cbf976e32cc4dd8cbf22012e3e5db8cb313761a8467b8d39198234ac69a86af082e4ef443b884b0fe221945c786c29bef12ac35082ff23ee21943d287ff10b20c3418b85931bed428e9ef83169adb06443ba87209a5f34148804bb7976e19443248bc8976f33ec3258bb6971f101488f47bb971e1eec5cc40c1837204240604d11803e00d41e14cdb8ffe212c370867b0dbe336c2654d098dc21b7c6b64cb39966153c2a28cf4996733dc2a48d2a8cfb32cc2a78cc08cef47c43d6830d0cfa19dc9de4ce399c619243258bba99c734443288bea99b734241d18cda9293000c4a44c959a82192c5e549bb8dc21b7c697490785fe1abc18c4045a16e3c548518045120d008e19f834100460c1c6b8494d85c20d821dec3bd1836315c2858c36877b0ef44cc851718190ef6609851118590846072911a81d74f6432981b50d4a03ac1da83bd1376465c4b0894d136a338c64a80310422437431a4961813a028c06d80e928e925360778955123a000c4a186df129a251448089610a9a1ab43258efa937726ec9ec870d064136d62548f78992b26d4671833d0de644a24ddc0eb27b21c344dd83b5077a249c9ec81b501de14a44da8ce3006244a43798db51fc2325486c4023813e008c91f4dcd8a8e37328a5c03102bd44a601884bb239d26ce4da833c81df44a44d9928714c203bc6945129a392452c8944d719ae2338a8e4cd231a72141466045c3813e00b48444489822e4822075d3d90ca606d438684891d06170c05a80eb03e144a667384f91ab136d69d0817501e2479a2e1d3d90ca63a0c2e1809d01721a443798db50679170e3298e830b86027405c91cf19c536d66da80ed04ee338a2e1c6930d2e12ec2e9819b2391122601a80210b4a12220dac5c3036a0ee48944e818d36212a720cc4f0a0230e20dac1b50b871c249ec85c318aa3a0472051e18d6e0d4c90288e108fe15bc07291e09c831bd46208c25189a317c60c8417090e3902949c423227b11dc23c8f3c836b06d4894c5c3227a44a463185c30d5e) (q (ReplayFast.packedGroup 6 0x266488049978d36265a373c0eb077a3ffa2d4d11f09c50ef640585a905fa1b9c1de8c531b0e2fac110830d0f5a21bc3578b7d0d850ef637385a905fa1a5c1de8a2d172a13d426f84dd027a0e6c507890f173327e428e8bae941f2e5451686e7141e14746094b95972a28b41de85970c8e1b9c2d486970d3a352c5ee8f8d17a12e562d486e7145a0bf43578c450b2e1b7c34e91f710ca21642568c3a945b202c6c486e790161b9c51690b3151a14646784a2d8dce28b45ca8b990a8a3da45f04b998b5228b45ca82fd01d6435c34e91f10f5a0c34110916722012e5651686e710162fe42d484c5077a1a5c9088d7b0a8a3caa516c6e71732193c4058c610d3a445462585452865243e1108f25121d266627a909509bd1b9e1de8eed0b2e191c36f85a905fa1a5c4cc86e70a8a28b44298fee945b1a7480b49999dda28b493f8998945b2e545c985011d4d2666776880b1c8228b44cc50c78dbe1a742bc45418c7e207c2a04eed90164cbc2cb86470dbe1a748638bdb0d6a3bb45f250c7a65e16a434b83bd10160bf4110830d0f5220d44878677873647a22d4c6770b523612858c6df0a9247ca84ac13d23f13ff630f851d1faa3ff44764f9ba18e16da7c6c4ad0dbe268c28489f88b53165c36f86772591160e2d4858296fb18845be4f3f873644b25e7c6af1f3520ce1d984e28fe3017c995467790661fc433b85011f1a2f3c2a286e121622f5a429c51b0a0227da419c7f10cee146c2808f8d179e151437083bd13ee191c27a869d0442215c8f288330626243c09e88528cef3cfc7c68bcf0fe203ac2a286e10cee2f5c86b90d48cef1a7432786769fdf1b848804f9b8b2e191c7cd4f8d8fe228b45e787f10d3a3cfc5cc864f0a8a1b84a194f3f979e26643f84ea79726156c256914710c6202479f49998c8e151437089989ce70884327869d212a129c6a54e419c823e326a5c2210d5e0bfc18687a90f5a20d443785bb1ce647da5e7cc4d077a1fc48c486e7979e1b9c5f186af04423a9c6a585971fde129c34184e307363bbe777890e9a971abc6a58f649fdf1a7484a4ea78d5e04f48cf8ea6979f1abc7f79167179e140477d4fef9f1a352c36f8fee9e571a74110885710664794189830d027a1a048f084e2977f088417f92f890a70e6c27247f1a66a202c99787f10316214a3f8c5450dc2131434e87f1177e3caa3f8c4c50cfe165c3f88d669e5715143708f2a90a7202c99a932f0a8a1b84262869d0686099c429859726862efe1108bbf17b5214e262885317f14d0e99785450dc2202c795c4c50d3a3caa60bcc17189d456e323915a869f14041a7519f8a02467a99ac80b1af93e6e3108f9aa65f202c63144c58c9e191c5fc43bd898a0ef498bc0eb1b010ef698b84c501d634f42a6932f17e21b7c34d83bd17a54cbe98b80eb098a34f4286854d265d0ef686b83bca65f363434d86df0c9650ca98bc4c501d63ffe4058d909f3b04142484f8d8c9e1a747c68677844219da7c6d11528653cee79d8c629e973cec6134d47820a0af492549a38d5e3e723f8d2110d3a3e2c2cb8f8d1af513163f88d371346351c7a586df0c8e131498b4f4b97d6355411084fb1d7d131637386af0d3a165c261822117a213ec2548f9c89873d2c26184c51ffd4c5e34e8857077a479479d8bd09a8f1fc469b8c3b134613ec62985970c8e1b7c5cb869d1a8e50ca4d1c80b1b11253e25485970c8e1b7c34e82ff0d6a4c5c03147f181d6435c3f8854d0d3a253c28689a30cee08848b383bd17b1268e3f8894f0a1a153434e880b01d64454a0089a293331a74a19494f8fe2153434e880b2422253c42b91e51066266427b8d6717b6088448784c70625266634e854d101648444a7885723ca42ac4cc8f9f0b663ce24ccc69d0a9a484442b91e5215612ac79c928104422f6a4a7d2110a9a1a746218c4f1332156c14547f19016351407590d7130a1a743f8894ea2b71b048ad88b89f4f3e9c8a953258d3a458a98cc6b505fe1fea981c1e101ed4c061d583a919754b269808bec9b6b11c42b7482fa59220ba405cdb501d64c0c6c044f1861e202c27853039b6a4c0c6c2509585fe425298bc5970dbe1a742548729105e1e8c48784c906214c0e6da9302994b00c46525303a6062fb2988cd6f0a8e34da981c5970dbe4c0634e8d6f18aa355c11082ff095a4be635a9094a5e71ca441788b896e32d5c2a48b709f2f1c244df8f7d0add3e2e94088569a8f1a747cb85470442351c79c86b51f152ede3088bb6a56b1ad417f9316a567199c31852b181464aca70ac2ff1c294abe42b91e51e762f8a950c6450de1214e11082ff10a54a0617f86b5103149fe2a28c4ca4134e849478031061242224efc9df02d62cb2903c17b1fad435e86b864b0c8e2fca8f0c39b0b7536de0708db6a3bf165c32051cd8a8a35da8e4c21f22d1465ea3390889f771b7c7dd4db5a3c236d24c2c54d1309458610e89dea23f39ec1d989b49b9b087c5904db58e121a8c378864501d6447c35091612236465c6e68ce91aee36d454251978d421c245f18bb31b6a27fa6e6d11b04423fbc2a28d7914ea33748b485191e721ea43d588350eda243c6a684091b9945ae3d28e3510b145a679c88cf1171459e37086df17c1458688f86a10e121a8c378864501d632b46578ba90dbe088417f830d0f5a1bac2a28ca6a297) (ReplayFast.packedGroup 6 0x1abc74286bd0646055c86b86c110ca20c445c821503622552484c2671211255607592091fc60cfc1a181e306b2104c04682f713be41f45088e9287a30a341e8494f804e505a4a2c659272d242620a8642808b18dc3024023808a03ac01486a70e161bc432c890904ee1a5c26f84dd1cf60ecc0d8802284ef03ac38585c313860cf44a2827705ae1c0434784dd1cf60ecc6b84945929e2fe2484c0eb00521a9c38586f10cb201141ad89430d2e0c1c184833709ba39ec1198175289e11142c886fd128a0c8c8538909220a18f487b49458d2250b24a1c35b06b203ac353870b0de219142e18bf9004e42240d884df094e1a3c72786d50c2224740018955128a240436f894297f31c2c40585a9988a16421ccc3991369011601480eb0a4e0c8c72792090d4e1c2c37886450cb2011434b82fd0d220c1c73d82330a6a04f426d84c50e061c042bf865b121216a4588c84923be105413390a5089d24265fc8c611ace417454648498b2e18fa2d4c84523ca0c3c63144c58a6a1a441ac835b03c61c2c9288581098a0e3437f45358d2e249c2d444c589b606dc227438d88f24ac2022c0eb00521a9c38586f10c8a011419e82670a4e1c2c2c088290e0a1aec32d8c0923be21148f28c4e808b00a407585270b86393c1ac8581008a092c35d8c3a808b03ac2e180290a4e393c353870b0de219644e1835910160d1c629863705e608b49088ca5064619140d4832b03c616049e7808f1886305c588838d098a39ec27190dd07360ecca27844b181246a40dc859703ea0cec022869d06c61f0c418884b0b6a14d44849400898b03ac2e180290a4e393c4e186a70e161bc4322868f09aa30ec37f84c518110e361c6884898a7314c0d8833e98a703ac014924f09b6135c293863705e608b44e185c30d4e1c2c37886590646393c1a383591016312c35d81b1036e0d0c2278267082a302470188490f920d8c1258b111885313e79d8bfa9813364c6304b1196223022625c1b1232d310e726902b209a41242078a1116992f9630f862116992f86992853e96fb317c7b48bf6941f0794075494f804e09ea2d6c5471899130e0b58fe08053435c014869d0d5e446c2d68b7d0986253c5078d7896fb2e6c5f18a0f8a8e3bea261d11b0d3a253c11084c31df5253e88d8c4d0a8e4ef22d6c6af17963d9461a44c58cb637fc8ef8a0f1f4100a6014894f05fa131434e921117862df42d68bf91af6151c85a45ad898a2f0c5be92110b2e16b45f589088b5b353c25485ac96fb48446948bcd1a8634cc2568b7c9787484434e8c4f186e31846218beb0a8e165c9614b9584422c5a4a7c94f01d638443228d411af21b842a384ab1729253e5e180eb1c22191417e894f17c22e6c25585470b2e1b7c34e8f9f10ae0ea49408baa97c3151c86384ab0a8e165c36f869d1ada4b0c607494f97c63134110894f1a992f0e5e58d310b2e1b7c61a8d27177f12b44c94bb197f608846314b958d3a3de41d48bb092932f946278cdf04420bfc1d48eee92871ad40da421183320842149c62316ed06d62cb869d04420bfc9794029836a00a41498397872e151c2a48cfe872f34cc2a98d0c805306d40148d7d0a8e3512014c0eb194a170c35186b71a5600a41cb89490a8e250a1cbc0eb0e161a8c35b8be106b20e5c34c4b7d8b2e264a4e1c35b03320cfa4c9c69d177d16fe1d486230b7d24867ec86d31fe5242634e8d9717f635a479d8597256916b634e92b521550e5e0cc86a30b8603ac1cb8c4b0b5a007c1e38b7c836b06d4484829312422f345fc8d391785248648481b505262fac3708bbd0d3a264c2cb89210dd6215c3d689c31a723d2a4e1cbeb0dc24a0469449939a863ed468f4921921206d41498c371a72309a484c1b5177a0a4c9088d331a9e34d4686429381d6196470841b5836a0a4c35b8b9517d61adc90884c50d521a744848bf90b2e018a484c69d0d6e484426290b48b770d6419e82d70e090a4e07581e5036a24843708909098a0a4c5e68bdb1e822802149c6e1098a1a7443a91ed10ba1e6441a8beb01d61c2c65285c304420a4c0c581990a7e150c2ac84150e060d642dd86ef1326393c4054993836611422ddc19900521a642c985bb0736270c507429381d61c2c2e1833f21120d0c0f18d2b06b20d6c0138267282e1bbc40582930ad6029437f847908a1242637080eb194a170c34e86a31a5600a486b86990b26264c62c8c531f162422629c0eb0d46435c2e18ca51a5600a434c859303321c2c5f08359132631641cb8c4b0b5a007c6294c5989563fb2629c18b0dc21a7443a91ed0a8610541e38a0e93271b8434e822110ba20d45db85b6924306d48c48d790dbe1a7495741b5836a1adc63141b5989a318c5cd80eb0e161a8c2e18ca51a5600a45f083590332062c86b869d1242317c6208c35036a12b47cf88210a860e6c20a8a0e924324844c98f9e989703ac61d8c458ad64f3a61dc70b0dfe199c9e74beb89563f321cbc38b072e283a5f0cdef0e012e5635b8d7c96fb283c89e842680530664385868f097600a41c58395141e28b61ac8fe70679283e40581b3089d202e24c849701ed0ef634b911e81d70ef407593168dcf207c8a940eb877a202c07586e71b1e283c2808d5c941f03ac40583bd0dce363c5f88c591bb23afa373c0eb21ae1b9c36f83bd239a265c6af499985fe)))) (q (q (ReplayFast.packedGroup 6 0x19cc7cd4f25a19a1b0a4d1c6a113453c3e27a8ebe9e0b1164248423380be08ca776c55105153a9e02f8b109d371a748034e858bc6176c8784e7d97121e5e3248b5c8cc3072404f8117246509be32b82f28013041431e82c308b2025c00487bf0cc100263cb8755001209ba3a7c0650e9d39ce10682489c9f17e48b94e41838a13a4508496988ce25a2701c45b09d625a26ffc0a105a603da6fec46107060f526f7c1311249376601e94149ba70df41f684c707593676086846d087a02fc0108420920b46e48028904874f0d1c1d348df8d5a237a6c9c46903ee34ca6c3c53109bd35ee0a588c89ae30fc488e4d6d8a9a14348164d678f4a1b8c1808e350e513576182834906311e7632a80750ba51bbe377879c93170af44c54d4f81764e7a424c6471091352e32391de91b3191c46c4d438ca64fa24bfc0fd12fd26fe38489be9877195461d40638d42018a69cc69b24c5231e04d88c6894304342504d3584a240da44fc6b9113d34ce2f191ab003134ae2018041010134a617782ed01ed347e2a4885699ef22441808cf699e301748e5815a937f1adc37f82dd137d334e35d86690e0121462a98850994b01741e14c9d822e49723bec273068116ae2d5877d237131de38082d7145a0d0409b81a091db05144764c6585a25132630c35706aa03da62ccd970c923482629d0bb20963c648df907892db02740518452929f25b4752894f1d81313e9fa93890899312e347869102751bd637a9092988b16941db85cc802303f4008467d8cfa15342a98cb8988712e40d34c3b8b4e089c2e74c178392069a604c037033648fa148c26b05212fbe91e8bee980b0ee422a4bf9876e12dc2714beb813e02841a14be18ca2121c2a7848c9623028c58841d983b20cfa5e1cbc3213e3c3c144904097872f0c142828d1e092f0e77a828720712efe02f85cc9283011c4a04b7d83a2069a58bc03120452c461c48036926324c4635851118ed24c62868930942304740b849df85aa0a02489c9131739270631e826e87331a5c34a8398935f1a846ce495f85b2091a0cbc197039604ea4aace7d218a0fc4864494f87de3aba4a4cbeb1f8634ca44bc8971ef5251634786068b87170c7268a112055250e9438c9c9263145c632491d8436497a48cc1350d31245e85d904b050a429a489cc0504d63182481c3f5081e3a222e1c9030b85243e16d8246921743ec87b907921b243b47479105203e0b1c2f181bf0e55240e12d824f1cb9240674990bd04aa41f247eccab006e055426f48b98176114244bcfe902f63a6a38ac9af0e29170e8328a111ce916ee185838a82bf01740af4579825a04bc34c4535863e1b5a24cc49920ca096473a449984ae098472e4211941e08421decc410a0a306217bc2211ff50a3e6a28a8f09fa35a2108c0230422435c13b828f05ee2eac28e89f685ef141428489f2851f0a3c17b8cd30a3a29a217bc2f70c3e14748a58a0a85ef165c36f8c0f0d5e39ca147c5050a12291213bcdfd1a4e142452f4211804613d4108828f122e246417b8277077a1a5c26e428f8422435c01184f511d2184448088b9051e09dc34b84dd077a225c481850712150a3e5e48b91162e45a2108d0d7004623f46cb84f5121e1b7c6a2821105fa2f0c4a4854712be14d2108c0eb09ea243c36f82111c9e125c24c8d450e16170c4e18913101625240c585bb17d6151c2ac8be084233514075870b09ea1a742c88559042215ac0f1828f17d6151c992853f0316244c17e85791785244e19f9089129e0d0a487c2770d2e0bf426f84dd1c9e04f41cd83bd1382243c49848fd804613d4075870b0d6e50b213bc94304ed22e645c89f709f227ca45cc51309fa2eaa29aca4709f229b217bcbcd17b613f4500428f9a66353c27e8a768053377c1864023941e00a407580230d7a0bdc34b8307051e137c26e8157064608cc29a904b044222e43538c0891730bf434b88b912020ef245cc8971206244c3578ffc8a6b00a401182f70d2e0a3c26e86bd09be0c8c18381570466412c29a88b9177a374c34e8954917324741de45358142027447e90a705123c62262cc8902d628a2147d0d7005203ac17b82fd00461a9c38586f10cb213144ef853520a60a3a262c0eb0e161a4448e86af1d0a131429a86c10e061c0426d88650afe196c4218b1118bd133e2cb84ce85ef251417b802300521a9c075870b0de219644ef88b8928b0bdc01186bd1d0a0c8c31b91029173170c07589c304ee0d645fc42f780521a9c075894500462df401188b9177e165c36f802300520bdc86b869d228e219441888d90736138c25389a2977f165c36f861f12ce33545df8cdc9173317c01482f701d6008c74286af0d82219441890d711b20e6c27184b70d1e22e4421891d0d7a0c8c2e1870b138630ec1ac8c171016078c179863704960f9404790ff20fa3a4c3c18b27049e42f261dc33d0e02099c32d91de982f0d642c08c3a85ef03ac01486a705ee302632c930692cf187c5d94955a86631342a48c249203000c48042f7827a008c17b8da518bd0bde07580292412008c35e832309ae435c2e186a712aa277c62586a90d7646044b38fe30d822194418884311724efc110821f0362019c4e1833f0686078c81083590df2505c17b81bd1016442422b90bd1a8e43fa4efc0031ed224024aac0290d4e135c0118c4b2302) (ReplayFast.packedGroup 6 0x11a41fb8495001e175c124400f87ee11a442f92b907b6003c76c8561086e3b7a91ec8951d9148ce1fa9222872b11dc1ca5223a3863b5a178c0e305aa0bc2794c0991e51486ea028ec69dd33ba47625081849e09547648de91f1f36ac9858eda9b57369c0288de89b4f0414163825507ee23424c6c4391da90e3e1c7916c86630ae403484b3249607d40ff828321023b32000c001001a0cc241ec5d7039e11ec03986010be23b2c77082b904ae223c41e92e501ee3b6c0878de9081e1d2c469c09b08b24b3a41ec5f11dc2180476582570572175c16b8ecd013207fc25991951db611643a5d1c31db1189e18a8ec4886f116c21b884d0fc6490c3f983d71f3a0df421488d31da910de15e845b0cc509760ba8ec480a73b94762400f86fa3b54007837b00a63b8415e810508b601ac3aa92610e961fe43df929b0852125412e865f0bae178c765898d1d92502c1268ecc84bb153c1c1837d1b4e36ac324843680a7014c130825d082737a40288ec880a717641fa82bd08b6014c1eb92bf0fb9014e15e85d908b6014c426866280a70df476a8015000e0af40828f8f05ca0a0c2ec83f50e6e1e2441e80830482189c6f48ecb0b5e014c9748ec9050a104c7664f8f8bb20af422d879b0fc6198a774d3a11d8d3b960dd81788bdf178c1be846907b917a62f785e89c13382475283f7223138261f583f11d7131f636f8c7c972338240be8e2295532aa414482851dd12aa677282871f612a9600f80bf0555271e4e38b91155205245524b91828a051c5c849c793ea271c0a589ee98fb1b843718c7c9f0350e47c04f059e0a3e3c2178eda9e0b10c42158ed892770104081893b1e09480e07d9472a3d701540b050b188563c1431e87f50fca106a782c42b1e093d6e081840d172d3bfe93a84909c970b0ca0c4e4780260f5270dce1b209a41f41288e929c37386c12c82531c99386e815825f1cb92b061a181d1067924064ea8af102922b0224cc499120133e677f8cf91c3609547ad4cf9a406095c70345df8bbe391c6f88cf90bbe391c6f88e4a9cb7044c90f4e478bbe097412f82531cb533e612b8e4699430fdc1f58ea8938b10048954233878e00d411949918aaa155c67c497d8c9242c24bcc97909f614344c8497992f214044be496d8ca625b24ced14723d632824b7c1451b3d25b61dc896c911f223c4e2496b933a25bc2a2896a933b15242a7899ca1c71a6c8715209813a028437682b0a40709641308f4ea3e70a241438f46a3e31a4434a8604a05315449384dd78c220ff46eb4df381d20394293856e9be30964130825f205137b66f891f11bda0a146f951f1850e0a247254e6981ce0394049835c9c93036c00d808c976f136c1e349c59c922714050809f0c223eb45db83410305392672486111f5a2712724c31f06a6060a43ec87d25b624326f8cdf11c920a347344f878ca63e1a8f0c8bf0621477e01a80330615475632985cca23f192436f86a1095a105c94088450c7d01d61dc80751a8542b636f86490aae212a808c64723913aee80888d89d57188488f42298caa0efc1144e838b4e089c6a143038d4a195437883b9017626f46a78ebb0b123a0c7558c4482830c0c0a0830e98a315444254be78d5e51bc79c4b9781024dbc39e4b319662314410e8b9696f342b45bc8be68d031a0418651cd8faa20428e5d2dd1bf93c769348f1ca0ab193c82a51bfa44616d28d5c73300fd1f363ea87cc888f111c7f5519f83862842695c1031a553eee3238fba958b2bdc0a48ac4a32f05d40188246a31318846af51698a2a299a8b3ca0b13a2052c52a4dd38096374a4c5c1051315150632484170a9215028a9d07d1fc60c5486d4f23839e07246d14361869232841b082671e450e561ca8426a2970d4c1bc505584423c92729ce5307f64152898c01f265144b616c8914a23f087c79251058caa173a836c10f03d5227e470889f1e79395e1dc84dc98cb11fc63241d983a607622efd0330bbe395a819d03304aa09448215033a066096c83650f780ca019c0358e2c97431ab42ad91d492730dfc20d8939075d2e365d08b8d043e2c3a21ac50d086920be2a384ab0b2e0eac0368417105d437602e84dca1b3194c2ea50cd81420b5c64e48d188d22342864c37125bd431e07d8082a18b19ac23f8702a16b0b5c14050b388de0f9a855d0ab209a42f4127907ca15742ac12e825320c942ae81e8257205542963868c610e05427e08b8590a12b1a7c2aa884aa0bb1c3c29386d48c27184c82e8b8aa1272e1459b82211645317610d821d18b9184e8498b830c262e1a849c61b0c42362a82ecd910c2e3652829c6231b210cd619a80f6a06f00fc040502d805e0f12811c03b0155407e09181709f53081c7d450178246064a803c1d10676068a802c5050d5a1894360920322613ffe02e815885c74a7c1714ffd8d7a18da7fdc3c5006605627f9c4eb0a3d3fbe01d80809fdb037c079849e9fd302a45004fe1803a3f827f3c0330341075e0eb817893170af490d898a9fc300cc1e24fd9862a3b2a2ddc035006616ea7e6c45f051a351a7e1c099056e0a1490e4fa1856e0ba27cfc7d30e913e6e089808e9f1b043c0e581f09f170824169922a9ef7072c9394f65821e07c27a5c00f002a12ca469c38911a53d06033806906393cee16d824a9e5f05247974f2b8a2a155482c4f259e4a)) (q (ReplayFast.packedGroup 6 0x3476b820b1d8a00547718ecf02723b2c18a8ed30dfa3b7c27690c9037a033c04b806705d21d5441280330ad214e4178c4271db10ba61058ec502723b2c18a8ed3002a3b8c0068ed708ce091637e8ede80333b2c1058ec505ba4be200ac1391d96082c76281bd012e003476b80cf0bc611a400a80191d9e24f46f48315048a3b4a00cc01504164bf47624015801a3b5c09c8ecb0bc6082c762811b004a00ac044801501f24d8c86480f71db63b3c18a847108da3b4c7688edf1db20da498e887c802b003476b846902723b2c2f1820b1d8a06f404b8067019e49843aa92210fbe0ba47679081127a00646f48015000a0f740b5921885d3082c76281391d963b4418a8ed3001a3b5c23481bd019e025c03387550fbe178c01983690f0237a417c937d01c63b6c21392b91db104e609c813b8062092209cc5d702723b842f9800d1dae3b8c234820b1d8a06f404b8067019e00cc01883e31d9e43249158f8b24c203d47668823084e4d4a09cc20b001a062c308813905b6034209ccc4b23e21814349813a81b304dc09c8602801b082c7628033001a07149a58ede801b082c76280d91d963b4418a8ed3253e37a47c793730bae033c019801d004a00ac0448da9048a0034767836906ba1aec4da82e904b209447708ec90bd61a6409c877685d300cc015820b1d8a0c5476980cf26e6175c7c7929f1bd209140448ed1001a3b3c1b488611db64d8c7948ecd280a3b1c04b84b303ee3b2417891ae801b033c8648f8f26e6175c94f8de904aa3ca4766820b1d8a0c547698331001a025c1af921a801b432419882e9001a52d43cf4245859e0b547678ecd2192095479440d9a53e37a47c7937304163b1403380310bf209147c5922b1dc23b3c76682d92192098476981c301b251941a487a11f414a7e019801d253d4de676994171d994dce01983e4a66b393c77040d981b23b3c0ca8ecb07c70b3406840d984163b147ec80d91d8e04e409b80311b52180c1f1860181ea091a1f1cda901b23b1c09b81390c060f8a0cac20b0c4d036608d820b1d8a070c06c8195266a18047ec533588f611d476f85391db11806067820b1d8a070c033933528ca208c01986011dc60f8c2eb91c326a73b6432fc63d0cbd4cd601984570e96180630083e88e973b8c232874a81b3082c76281c30132019c067877501b23e3e22b9352927b43242f181671f1e3b22486ced90bae4fd23b9c0250056022407c936301ee11cc76d46038bfa180c34c420b811205e2067c2b5006248ac06740d1806248aa067c02500563b2c16282b91da63b3c49e8ecb058e3b8c23c8ed908fa3b5c1c1847f1dbe0afc76682b91d9e0b1476980d1019e0ad408d803104f60a0414b832b06763b2476381f7121a1dcc38e803f041548ce01a83e48843176c163825904821e343df9334804f00c4044825d08be4d8c2eb803500ce4dcc0138ecb041217e47668ee101320b0c930882d10461fcc32f863d1db211d4210842924661242013d373005a009c04493790132026c7668ed9059611d49685379858e019c22f936303ea0224930929b062a3b4476982cf06d20d7419582f3050609d493e8ecca6e700b401381c503863b7c769847b12794c4e22f82c90fb115862b08ed2a2770b2c89d525d85a24972152c2a52625270616189c09223175c488936f911a3b2a488c5e31dc62444768536981320a1492553658ff2123a9b1c10304154d3e040800707ad4d1e1f5935681134d1c9a780891fb14d868c28ed0a2770a5c89d535da65a3b529a3c1cd1da5460e1078280a1930404105c2251bd10226044820a868b17e4123420b84163b8c8c18de8841703c4915820104123b34105934701be07240e68ec7068a3b4c768832d21923b347648ecf05560a14587408981e248ac06f8088a68f03c4915801f01be02349a3534f83963b129a3cde901be03c491582011d92096c76782f91bd23b4412d83711d9d0f661ec8ed4a65348ac76543918722138a8c1c1cb039a3b147698fd91da2019c06f80f1265204048c15329839a3b4c16481cf1dbe11ac0e48ec7012e06ec07887550f7e4ca43315183a3063b3a9a2cf8b01323b329a1c29705e94cd616384570cc54cbe081874ea657045476753298bae092a992d2131d914c5e204930b87d20e1c76a52bf8bae0b4c76682cd1d9e0b6c7718067056a4afca32498d931a127a8ddc105056a0b6416a8ecb1d9a36ac8408ec921a646ec42652fd859a0b3c76592f9862a3b4a979c2ab050a096c58952e9856e0a14172491982ea04cc48c52db8dfa3b8a967c4ed04b94b263ea9151049a3b5c2eb85f307b60ff47705215a42a3b22961c3f707f63b6c2bf8edc819b033406a845b08b2117422f8ed71db23b7c77180a327ea319441e8ecea5630e4c8b65197a4c601ac767810504b600fc0418733232e3b2c15c8da71dc611fc23c8edf1db2516c774c1c503823ba28cbd2631d9e041412d803f01061cf43fc873b0f421ccc3ea92b10bae4ad4771847f08f23b7c76c8dfd09da465c76252b59d9e096c08282bd049a0b941428ecca563115c08292b91db211e4771800f801e1252957c10f285637a4931825b007e49a294fd1af01c6023293fc3711da149ce00e918aa4d3040c041526387ee0fac6f493091da9213614292fc8ac3070c0df8ee8886f36ac7658201020a1f8c3f9884d2486) (q (ReplayFast.packedGroup 6 0x45d49cf82f28473034461780151dc2034496f8ee3004e3b2c2f18ed70bae4fd476c82251bd23b34076920f1da903b631e848108ca01042018f05127216bc31840d1804e3b2c2eb80151dc203449b582f51dc603d416585e31d9a3b5c8b98ed50c620fa49fa837b1db203b476d893f0ca6114a076c465044a37a49b184032161034617680d112223b5a068c0151dc2175c31a808901a211ec1d0847d1dc5034603980f7005e0fa2013c5d71119005600a85d726de005444780890bb617747718ed705a237da00aced1002a009c076928c804f01c4765806f0c4e3b4a00ac2251bd2005412c825f264a3b2a00ac0151dc6223c04480271d960cdc3c080f6804f034400a8ee3111e08946f4800d01124b2c0138ed724263b241ed81750471009e22b82cd111e0034044886108f60f7c76d8edf084200e401391a8884308946f482cd111e02244308edb081e4d8c934873b0e7a20fc3fc8629092a1af42b885730a623b72068c0d126dd0f6e1128de907fa00fc22b800d01124eb40418ed90e6611dc3ea8edf259e0f6a068c0151dc6223c1128de901120b1c19b92d301ee3b3406890d30fd21ccc2108ed708d21c5a210c2251bd24c5c1128de9010601049854337858e223c1128de9011203d422b83370e2e3b5c430847b08ea3b6c76f8ed9081e234c21081c1038e07fc7638ed31d9a0ceca2181f71d911c5e1fe8716866f08946f4820b0471005644782251bd2022400a82d11db603dc9b1845708fa11e423f8ed71db23b7c95c809b0fba490c9108667104a4eb401f8ec928da3b2c4c190d31da63b34a21833b066e1dda412c2251bd2096412f8ecb28da3b223f1cecf1d921e3616593428ee70bd414189c08bdf17cc1264569a52a3b7a209ced71d9615a42098ec88ad30ae4035936308ae00340448dab1dc611e423f8ed91dbe026c1c192631dd21f6492192cf07a9104e16f80f5011208948cb8de884133b8c23f8edf00d64d8c22b820104123b2476682b71dd24da21ecd23306890bc601f82bd219223440418ecb0e6601c492c8089057a502c4688ecd1bfe3b2a001c2f11d9e3b842398089044a045c6f4800304aa3b2c16d85f30ef5000e2f58edd219211cc00185691d9a1ccc1ec8ecb05b6104a2f5c11708e64a922b4c2251bd211cc006808909ea15a40438175286115a620383fb1daa4cf476b43d9801a1fa486985d7251e3b1418a8ed305ba19aa001c2251bd2045c239808901420b5c86692eb00e6000c7628ed7191e3b74a1884eb010e4b746fe8ed9109e175c8b783d8882717cc33543e3870e158a178c4731b520464168849f05d33b4408c937d06e6195c17a423984723b1444790c91d9e4d8c76d808901a2218476b83fd01f20ba49bb8edf09da28ea174d0c924fe3b3a11cd0c91d9e4d8c76d8089286249fc92841678b161272068c20b1d8a432497e8ece819f069c763402587fa502200cc08900e237fc76687330fc6223c07b82db1dc61194725401582324972006c033001a3b5c00a845708c20bc200ac025005602241f18edf0032059c771847f01ee50ac0068ed724c6059c77183e31dbe03441128de904163b140678067002a00642b485eb264e070c17440d182ce3b8c0688ecb07c63b7c012802b044a31946f482551d9d059e00c81671d9e082c76280d10ee63b2a0b3c00d1dae034476583e31dbe0064012802b044a4b946f48da71db5006600a80d11d96003476b820b1d8a006477185e3062a3b4c16782d51d9e3b3484091bb21a63b6c3c687df28be17bc76c916f1da900660688018802b0f8c76f800d1dae082c762808909d63b7400a93630ad23b6c07a9126802b003476b820b1d8a13ac76e80d11d960f8c76f8025005600540e18ed3044a160437e8de91dc6059c9728edb1b4e3b3ca26836d1251059e2c0813b81ea464a00ac0d11d96003476b88251da6005416782d505ba3b3c7668ee3013207fc2f1908112f5005609d820b1d8a03447658ed1104a3b4c0068ed707c63b7c00a8ec700ce033c0449289248e21f4450823902ce3b3c1b4940506ba3b34195927d05060bca0b3c16704aa104a450c0d11d960054763820b1d8a019c06780311e5212cc76681f70676476ca028ec928860a0c1af921d1d9d21f62f192da904b082c76280d11fb104ee1f18edf0066026c8d18ed881a3034409d82cd1d9e43241058ec505b23b4c0e192be8c0711dc8c94569804a00ac04480f926c603dc2388eda87c715a476583e31d9e43241058ec5038a00c412492bf245515a61058ec5062a3b4c2b48ecf0c06156476883691e7a0c9a3c0c20b1d8a0b3c97c4773862a3b4c768836924ed180e2b48ecf04163b1400a8ec701120b4418a8ed306da04541ae819b03d117ae01985ea8ad300742b4918b1bd104e62f19081027115a6864820b1d8a07140068ed709da033c01982550272178c2ee8ee31dc215a42f5c09b1db211e4213456984163b1406781c51da2003476b84ed023648c4a18831511423b4a09cd3b51e960f7200ac01502710ba637e8ed2832b06547654015802a3b8c012802b01120b443b992d1002a3b8c1058ec5037a025c0068ed700ce033c22b847908fe11cc3aa8ed91dbe3b6c3ef856882730054771820b1d8a06f404b800d1dae019c0678ecf21920ba43aa87df027211e423f84731db23b7c76d8569870613b493183d48273) (ReplayFast.packedGroup 6 0x11a409c83fb09da3b7476f857f230d00167628015001e3b2c15c82251bd20954864806500723b8c2f18469027226e4259882d000a05ac8d54039804e3b6c00a800f1d960ae41128de904aa000c23985dd1372220c4408ed91dbe16144278ecd21a61fa439993a91daa10e424e4027879a00540078ecb057208946f48255219202246d3841307ee116c77180271d9a028416b80f700de3b1401c888700ca20b4993873302d6021a01cc1c300723b4a013c00f1d9608946f480151b4e3b8c1e68413001a006476982dd004e00e476281d5013e3b1c0e08568807307141224027801e3b2c04c845b044a37a41fb8015057209548648065001a022441693270e66021c0b5825c80330654007c015219208946f4800f056a0b6c1698ee31d9a006476d845f00723b5c1fb80271d9210dc02985d70cc5014e1128de9002a432400782d31d9a006476d80391dae0fdc01388851d9100e600c8edb001e0b4c76682db1dc603d41128de90072393c2fc8ed527ea03b476c4039802a006476d82251bd23b84130840f1699009e01f825b01061cec3d092e88033003c1698ecd05b63b8c00a90c9044a37a40138ee104c20064764923725d218f43cf8ed90e6e45bc9d48ed4803300540138ee1044a37a41308071001a080400c8ea71daa10245a64019840200541128de904c2003c1698ecd05b63b8c07a80e700e2003476c863d00324ea476a805f006e0e1c76b83fd1695009e013930f1dad009e013803922de3b6201cc00f05a63b3416d8ee30c7a009c07a8015044a37a402980391d9203441784053844a37a412d8ec900730804a074027844a37a476a83f1004e003c1698ecd002a0b7c44292f31d91009e00782db1dc611a41698ecd01320b6476982b501ea005486482251bd2175c12180391db2120c76a804106fa0fc401393aa80733b8c766809905be08946f4863d0706009c5a583f11daa503c76482ab050a2c7a013c5d708d243241128de900ca0034044825b1d92503c76a83f107ae490c0ba87d903863b12007c071002a08946f48089001e3b6c91a8ed900723b5c10480268073003c76d8071011211bc07b802f111e3b842fc9388804f003c76d80710112009c76f847101ee11c41128de909464b0c4714027801e3b6c00a82251bd20034044802707fa0fec0018edd1dc600e415e90c9044a37a403293b30f36022415e925524a1009e230809b001e3b6c0388015219208946f4802700063b8c15e8ee90e3e1d3c2eb803f28c63b2201cc1c504b9009e00a82251bd2022444780f708e63b8c2ec82bd1dd2220a007c00f044a37a4770840f002a09845a6400f802a08946f480271dae014c2eb85f31dc60af400780390413096c91e4039a19208946f482390072001c020803f10be3b5476487dd0b9208043d09201045d003e22d82251bd20fdc86487330e7a1f543fc800e80a7009c76b801505be08946f4808928c63b2401f825b04721cec3d092b5048e08243bd40278bf20f6200acecf002a3b8402980271d9617e4446402784be3b6c767805300e60224152802708be11647718ed905a2028c07b4027854a3b44767805300e602240138ee305a24b7c07b818306d24492013cecf054a014c039800d0112009c76c80a307b603da013cecf004e09bc76682bf04be3b6c9b182251bd2019417480990eaa1efc32f42e99da23b3c9ac8560854b09bc76681ff057e08946f4825f1db64d8c767805300ca03d422b847b08ea11f476f8ed91dc63ba404c926125361dca137c2251bd209bc12887e284df097c76d93631d9e014c039802701120a94969826f08ae11ec23a847d1d923b7c76c8ee303ee026c4ae82c724420cdc25942a584be3b6c9b18ecf00a601cc01380151dc208946f4806501123b3404c82bf21a61e2491082e9054a03dc22b847b24c23b7c19bcee511fe3b12152cecd014623bc1528ed885d33b3404c9363044a37a403282d1059e3b8c769856126250a962f88ee30c7a23c2137c78d1d9d097e767805308de097c251893f04de3b44708832084bf0054029846f00063b8c044807325a63b34161893f0852009c12f843b088a3b6476a84650c7a0dfc20d87eb10461992029c027002a36a476b833700a6000c77182a5093e0dec174842908d208946f482cb1d9a097c21d84451db23b5431e83f108364b541eb437b87060df44c68ed8854b1ddc02983371dae08946f483a11db2120c76a83f11dae005419b805307423b642418ed506fa000c771837b00a608946f480891b52094417982a51d910e8676b801500a6000c7718469066e009c1c180d107ae1f5c92382f905e60b2c1418ecd03fe27021bdc4691a66364c0ff8ec922763b32068c2251bd20fec251858b1db9014e19b8ed7004e022476d84211db2014c76680a125a64b2c76583a100de3b141128de906f61cac16280d086f7070c06840539dae009c1128de91db6108476c86290f023b2c15f837b00a61caa3c0c337011201c416683348c53108476c8ed71db618a43bbd26f1d9518a601382251bd24ae43eb924703fe0afc39592df1dc615844e082cf2539108619b800d0112028c9658ecb24fe0be41edc2cf1da60c5412e43a181122314969437b9da20da497c433781ea4d8212fcda906e63b4211cc3f724d103461b68ed2804f009c76585d701a24b7c77185e31dae4fd411c8edb127e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dda47fc45f1f3908462d78210804716bc011487d81e221f2008c1bf002123c612a945891df1184a3f48ed88b64d1a471c29d23f9234e0e5925091a303ec7f748cf8076431a462c17d1c8112ce2738968888f1c2c25942e9836e0ba2178c1b105e10436086844691730d6463b41b58c9e06d2420c549108122ae32391289143117c6a348878c964502441c6a12501220632788aa90fb0d5466d428f84ee0a3a430c5551e4d0e461c38390824b0494508485da3860f84228410982123faa2bdc1090af5213e02d91fe907f06f480f483d850e408a412c059071211041e2482381fa52ea3f6c1d1282d1fae16b93c08ea7071c3a940d581aa38241fd83f307da3a8a06ac0d50fd6101c1ff8eac8fd744442068e9e81ab035488947e9a0d243aa3f1c15702aa160a3eec2d904951efe1a4879a8cdb4554075459f8b2a167c33644898e1a1222368d2650da11e7e35c8deb13424bbc2f2479b860a47d23c4c52709bd1e06094813509bd1dee32b920a8ef3470c97d47778b46350a3bac6a512a5003e239800e8987142426147738c3a08f484740d581aa44aa2dbc8310ffe16dc374948c8eab017c11943118b6e233c18842958152155c8ab82948e9f086c10e8c5a8d3f1a7434f8cc28e2b1944628439d8e2a0e746608a570a0e348a241c4db09051d2e02e8bb688eb11d45548ee68e5704540f8471f82d60612188c30106211c5e7c293fc8dcf171431846dd8a4e1b72340c4170dce18fa33ac69f27b9122624487028ccb1abc331c69b24d5197e1a98489240918a6386914a8c4f1b8c18288588c2b011c1d68f9f0159180e350885d0dd620d43d686810b6d178e0a48bc68aeb4c0466383a519f915a62a7857480530c0401445618be63cea259c6bb0ad6199c37f44898e1a0de463287008907017471f83c688eb02945548faf051a3f2221dc0ff007626dc95c4437872646ba210c2d926bd107601880351a223e1c1e34419920210640a3814b1425106652d81451861104e08480c287b71aec38143d9a62a1c0a1d0c11f1bb10dee2319424866f016c02b81b8858f0b1c962433182560682178c12b03920682174c10905cb015405f4185828a06147d588c885a70e4c1f242bfa342342a152c6150c3a2e0a14fc68725fd09c6286904e84df0cec14f425f8dc6416212ec6471d3509161a98f7c80db0eac03642438cf24572117c6750ce215549ee420ba1b642a419690208413195c15941ff8aaa2b620eac033004205620cac195028e0524561419595ea051461a418f814611dca25400380063c4477b82851e0d04e6585814518c503b6376837881bb3f7c7b8817b1d19035e0e98eea81ab38242018eae81a3195c24f40cf85fe23b2066c6550ba5022617f8f2f10ca453a039c037195620ca038c0dd0912045c753845080df195c0754053889a114c01cc10d0179006632b88b8802b11740e3882c801f0b74a28400d88ba03fc216853903261de43ba87ed0e8a106400380ac8007000c85082892085000e1468287207500060018001022a3b3c15d8ed3056e3b3415e8ee305723b2c06b820b1d8a08946f4800d1dae003c39992c909da0912007c001022a3b3c0068ed700060aec76982b91d964abc90a400d80060adc76682bd1dc60ae48a88eca8007000406e8003019a50aa001c00325063b42001c001265608946f4800304b6095400a8ec904023b2a001c20b1d8a3b4c7ec82251bd2000c01f8ec904020004070922a8007082c7628ed3038608946f48065000203e4007882d0e66003476a80e1285622540018ec8802b000407082251bd20954994400d800208946f4800d2855003e1058ec51da64d147ec40058b02180a001c2251bd2096c00080f901c6020c9578ed7081e4cd2000c0051dae0004001847b1dd23b7a001c0051dae08946f48015001e3b2c12a800104163b140e18ed3011201cca0b8ecd0572432400187330e761fa43d090d305ca21342eb82831d9248341f4400380063b6c0028ed7044a37a400a800f1d960954006935c8003000c76d8053000a3b5c00a800f1d960ae41128de904aa432400c8ed50082100c3a780010136243200cc0051dae0e1c0028ed7235e014c0028ed7044a37a400a800f1d96095486484751db2026c1f285d700320cc4769400d8082100c934400380a6001476b8073002a003c76582b9044a37a412a90c900ca0224237800d0006223c07b82d71d9a026401c87d91e521cdc2eb93a922ea3b5201cc00d000a3b5c039846f0112000c44780f705ba1582006c0051dae01c40378ed91dc6001476b846f011201cc0688039282e3b3431e800f1d9607fc0298015057208946f48255001a434c3c392470fca09c4195849f085210740c780ce81a3001476b846f00a601cc00a800f1d960ae41128de904aa432404480d11e5200649bc40d1800a3b5c038c5d7216500e676981c7007101be002922280a7001476b874b00de014c76f406f801e3b2c10586271da6001476b80730112117423584631db63b8c76c82dd2469014e06a80051dae0054864883d2891009e2368482800b009c76d8005001a02240ba8ec5038a00e68ca8ede800b00340448175004e3b6c00a800f1d960ae41128de904aa432400285d700723b8c00187171106119c76c8edf004e3b6c2c28602807308946f48015001e3b2c76280271db60ae412a90c911a2) (ReplayFast.packedGroup 6 0x256464e466192b219824dbc95918c926d64ac8c08873325641cc497d92b22c4247ec95911f9230e4ac89b49123256491f486192b23472426c9591d41163e4ac858e905f2564461480b92b2505a403c95927611b464ac93ce8aeb256497244d192b2466207bc95901ed00de4ac8036865f2564655406f998e0cbc03787090d4633a456e85551832052c2689155176633541108a4515c22242268c32f19d215d466a8add1832052c2aa84a9100e134229ec14b028e2812197c32f00de33a43518709109232ec677853d19b916a61d58a3683ff156c368406f83fe01bc6798add19ca218460c406f99aa0cbc0ff85a900de33a407784a9109a20bc4018cf310163392426c54d19c920be0ff80ef19e61ab416e8efb1831202e05d8d99228d16a667480ef0cfa16a466a467d8c9a32ea2d4c67d105d07fe2d481fe9007193c5d941ff83fe33546798c191b622b722d4c95919d21c2c197880310921a2c3438beb138628b4405852f12b21c2c2d44849a2aa0842401ccd50fc212a44018ce90aea0a3c16e8f78905f12a416e882f197a4354605482f85ba3ed2401c5470aa632da3fec2dd19251fb60b58cd48f8f195c8da47478cae36f2301c21f0b2a0bfc7c48ddc8a2b0a0485a82d50e0107fe2a381fe836b1ad40da432f998e145435b8709065e18446368cdd183226dc0a48a44865f145419786bf19ba151c6748bb31832193c11082dd0c051afe38486a322a914566638cf318da337460c8a450a2a2b3a34fc4fb19a90ac632b80bb05610cbe1978cba8bdf25640f08c32865f3374674832f19de331c29ec4170a920eac25585ef0c2223a427a831710061ff442391ed1092338c29e45ef8756105c4178ce31c810cbe65d8cc70fc21a7c16e8c6d19d233746778cf30b2e105c25583ab0aa63de47dd897d134a1afc197457d8c623eb2173ca47186d0b763708cdc858f1f1c2be42b98c6223a215bc6e122c9088e0e481b103d105ce4ac809d23d600dc655808b87661372034c45d273a10c407f87490ff201a41f5849080d34e743a487f901fe10c422e8edf273a1d1c3d0873f01fe0254045908d044601a477290ca80d3022c84680690bde3fe49ce873f01fe117404a82b91a46005481281732219088e4ac806908ba038407a82b51a460054812910d0fda0b3c16e90af219644dc1638eaf109a48ec82b408b856e0b3415b845d0bde3fe49ce873f01fe0254173808b105a4dec111910d059244da045c06501163aba173c1c12742409215bd39d0bde3fe43a387a10e7e03fc218845d008e025486582b705ce348c41690250376501a173d0cb056e03fc22e80651d5e02bc173857106be3e322f7d39d0e921fe439f80ff0862117404a8067038a34cc4168edd211a3b8477190cb056f0af415b91370bde42ba771c43101fe4e743a487f926fe3b8a772d18521d93b8e22e8481073603542484ee188ba3b7e89a840109213b7615a82c5057244349bd90ca9a6713b46994c2f822a30ba46fc50911bd3b6e1be83ac915312a433a4319842a3afa182c649115108ee182823b069a0c6276cc6a50caa45da705cf4f1c1609447a34ed78aae198a76ac6a7260d13c60b582ff09e13b4e9038f669da338841278e1e9d9f09447de4ecda0ba149c34784de9d9719549054ec98d4a19548bf4ec785fe1fba68fc6e11a3d3b1605d82089d3719547084e8581960202659c70b1965057e26d815e8b3f152ca3e459d8b3a167a6b8c25b1cc926ee02e89ba8cbf0d4c892865e9867318424447838f063af46b8912e92231a5434886970c1630cc8f847838f0624447594e4f83ae495c72c41278ca60ee40934c018dd23002725c5a70402173a720c8d927e62122598cb791661383e31e90b69b37027c6cd4dd59bb23752704c45f131537fe08294289bef37dc78b81051e1137de07e80ff217137666ec8df197ca33a46f4c6251705376667990531715271641b835c87df0fbc4e24493a24244d41f59142815f02bc2494dcb820a42c26d5c2e117f502be93a80ae9b4f369c2b74da98e16334a6d3c70b0e01312e9be80f5189516460e78590801f1c2c414800f0b21364e02b82309537153c54d4d478a3a14145354ae989b605724bdc97b15d215446894d3391da4ebc9ce48b3814222ca691c097248133f6274883e99cf037c07984a28b73165410f85b899b70d4c19e4cd78aae2922661d1091d0a41f2660c19513b2052c50a49b98c6626e2650c45f1b95323e8f9800099071c04632870298ef46b441f4c5185e642e2625c1190945291e4a18ce70a06291a61bc94314da335c28c8d58986310dc30745b98c2e16e25dbce570d26350a4dbc6d509ea26da5a5c1d303452b3e0a489b6912714344494a29803640b2413c593169515de567814514510e9e6a0864919f90d8e41387c306c60e9c2bb4b4b8736033258fcac7028a2862568cad1180e051451a4b03869249323d3c349060a1e9a562c1cd07b12aa6707817f1e6d298604e82aa94af19246124a1798e619346414a13843e00a24e0c05f257526e63099102936f3bc4449498d931a2b140a38145186d263653089db0296285a4c1c34924e104e609c8a8e92f7153c2ab8b0292d30c0410f88aa92bb4b849848f9b08a924fe7f084e2927b0b141609062927344948f3400f822e003a488c3f519410a463258290921b37c48194901839e)) (q (ReplayFast.packedGroup 6 0x2c9c1ca8de289e31b4c1b588e11efa320c16d82d78bbe2d32004c04501ce07940ed800924720aa61b58f9680130aa42ac80e703ca126c02286b700de1c3400482e903b6078409e86a70de213d426d84d71be6291416b8c33227a01a465a8cb7181612b4278406980d21d64216842b1e251d6686f84311e290b5e17486b706d60dc47d488e111660aac32c42a981ce0114037870d00120ba40ab86a70de239641b5836d2472135c32c806f137e1adc353918326760aaa034cf1721ea10bc870400980de039c02282d7097211a49708069096e149c24d89270e1a1a9c378835f097a07840ed928f182e3e5c1b5836d148e44f452280dd0eb21bf432c828305520a843fe8839001221360bd8f4904b63d8a41ccfd11f66096c71347fd83520a0c05b82a9054200dc0fa87fd1072002674a8e3d1d1639ac73a81bd001120e608183951ede3d7c7b18f770c7a1e423fecfdd1fa23f947d98dff1f951d667d6843fa5663cf21cac11d007a020c0bd875885af138c7f086a705ae11a21b2c5bb06164e5216bc6b700b21a52022c0e700de1a9c02287c70ffa079441c82d709ae1364173868f03c20d941ca9195089d0d9638687030dfe024c1b58a470cce26e216bc83900de039c02287fd02aa07940ab86a70f8e10a438686f10352499c92782d70d76460404981770a620b9c8f48613241e400c8138ec1226a3cb41d9843f21ee025c09180fb007600dc89f80ad03ea0d92245ce69148d0b5e03786a701ce01143fe81570f8e4c6c0f0883902aa0794386835f035214c417391e907660b5c8c980f5235211fc106870106d64e0c62942d78e1a0b5c38186ff01260d549c18a471786199c5da8bab175a2ebc30986af0a8a122a41cc06f01ce01143fe86a7101b1f1c90b48038ada19ac38247fd83ca361c353870d0de2079425c84690f83112c8e94469982e06e2022c06f01ce0114353870d0cb21bc2034c4df09ca12e425b8c1708d101163fe849b00de200c0ab80450d1e1aec8c081770a620b9c8f486132286400c898884d227e0ba4796842d146e05ac65a404580de200c09e82830ffa126c07386a70e1a1bc432287c10d2612dc26b84d905ce0ba4406870d03c201148178702808b1c341b58a4700d211ec37e8045137101a637f91230cce01a2406c965123e25ac6cf40698c2618b489091431e5a01a48a247c180de1ff429887c090071ff403788030d1e361a401c7fd00de474c40181b91fc2305a401c06f0d4e02dc34a47fd83ca039a2c9c56d159d071e34a84e281cf32342c98ce500de1a9c07381c70e1219b46748839148919f65d589f3175a20345d7459380de164c0e344a58d42458a245c55b09490d3e6098c0f069e30420e3c0e700de071c6748c8d19e629145d988030916339433e854519b919f634e87fc89171a9c16e870b0d5e21244998cd4890b306c5028509181d0b666758a410a12333a0e3cc8d050601bc6748cf3148a30644a38ce50a36071c75f86af042a0b6470641c78d3a255c4ad82dd0cfa32ec755854f21c649c4246828b0576122c24281c72495251e35382dd0e164c1c357915519aa1914499ccdd197614242a4905886473ce410a832291bf0e6c435ce351345182e66f8a3d0a12332a073cc8d0c1633a4073870900de1a9c6368c19148a339441c91551766088492f87a50f8649ec5a648398d3a1adc38482dd0cfa32ec66a854f0a06212c1b147c18d4e137c26e81570d2b16ec1e2460b81ce01bc2c9c52717d113c635a84f0898b0d243e0879a88d326ec1e244218a8a2e82191cfd31d890b6616f8ec485af457c11a870681cf039c19182e70a6218dc6ec9102859b33842808cd084274e847bd40e79bb2039a105c60b0c0e069e8ef843681cf01bc073813d0842084c16c856d02aa069c0ba81570ad606a4191863721b63f8c810806702461b440708da9011a4d4474990f1041644242349153049a0b3485490bd02021c8a105c2d105b60b5c24c820b16711086447893312ca251c48f83010d5a52f2109c2d900de039c0ab813d0ada0c8c210835d01c20b3c046863709322ce45938b4f13c6237c5a240e785b201bc073868f1939039e38580e706460b6431b84c503ae1c041098da905b6184c8a944c5813e0284447820b1265084e16c856b0da1039e19482d90ada15ac037870b19d2108492b835d01ce038416a8213098a3764116808f1fc63dd470d8e9302f6278a262c8030dfa1bec03786a70c2218b42c984e3098a4d3434a8e008b271a4c34b8c3084271a9c64e86930d2e12dc62181b90b024ccc05b821311f9131635384df09c61a6427a839b0b2616d441c88350f5a21ac3638c6f098a306a633c9270da1131692f822117690b6638582d907b61c14309862d28920c8c86d910721e213147f181dd02f1131626284ed0692319a589c28d16250b661948637039a0d7407082d9059e023c24c8b4c993b160426f4c938a7a3db2610c3530e1a4814664870082173bb461090288187042c061495982d63fc2459c9591165320e4ac8d9a98672564619465f92b2197a007c959001d213e4ac884e98cb256464147e392b21f8a244c9590911063e4ac818e883b256420e458392b2160a630c9591d4d01ce4ac8072986f25649814c0992b24f52588c95921492b864ac90cc936725644d9433592b20cd2567c9591a51291e4ac8c609387) (q (ReplayFast.packedGroup 6 0xc26353917685733ce43d68ad30dd5094e312820b8d7a1d62007c4c1001e189435e86110eb22d3c3778bad0d76111c385820b1672094c34b855d145a10cc26c8c6684a7168c353888f239e1a64184825309ea10cc4b283b710c1094e4478da504a604f41a38bf909c60efc4da420b8dde111c35d86250982003c35e86110eb2168c353888f04160ae434b84370c0a0b6c368455d89ea13542ae8ebe8573189435e87590b461bbc22386bb0c221304353820b001e2d3c34c820d061615e409b8b8f09c5094e17f86af1d7e1cc4a3c82531241003e312861109821af43ac8b4f09e20ae4312888f098218445d086af15da0b7434d887520b21ebc27a800f13510ae631284c10c221af43ac8b4f09e2189426086110d7a1d644a286af15da0b7434d88750dd641643d787ad09ea10cc35d8ad9046e0ae42428d5d0aee46e24a2c6ef03ca2512377cbad0982184431286bd0eb22d3c88786ef19b12eb63128aed05ba1abc82c86251757246452249458c4a184426086bd0eb22d3c2788ba10982189435786110d7a1d642d18aed05ba223c35d844720b213d4219884d076e15b48d786050cd2079c07b44338b46184421984e523a2496c9068944974318945d986af0c4a184426086bd0eb22d3c1228aed05ba416430886bd0eb22d3c1228c1905ba1a6c37587ad2216266259ccc0b0a923042312c62512de2e843088b390b46441418c89a8974318944b786250982184459c8b4f103a446c5ae943716ed2d4662f8b9b180e267460147318e62241a5a7c5a3158d2d2628e851714fd2d1e63e881d180631cc5a2c54f22012ce630f8de89117375c4458e9f08023ab2481c9031d1a0ff48754ae384d602a478149e795fa1524571469f8a96341a260c4c1198e13043128b628bcb31ac4758a18898313042f2869e898313044d4487384363afa2f2c9a90a2213066f8861110e61abc8fb88650ffe3afc8308215099213042f2865313cd2c9e0758d8519522fb44ce8c7e90e737e48ec86af23ee21943ff87a50b46416432285cd0bca0e6c10a8872963f05740004aed99de192c5d9499d84d62672572c6e30dbe2e8a56dc3b523a92b662d189a1070e181a569ccef0c9232ea563c3b923a928ee545864b13fd27ce6128c5f082e31324f3c3170996278e2a98d0a93772d442ab8a98909f154c54b461b822a0bd230cc619169a186c67646198c4a18645c345d5803a0efc2ea8611188a1a9444785cd0d261a344274999968a14045a345d5911e18442ea85cf132f0efc60444fb89f645a4692498f8aa62b924c5c54f20b124fe371893e92df141428e89e6855f0ab46c982ae92d742b468f8aec92cb437426f484f909e138a4adcdfb14121424614422f828e08ba0ffc54503fd0a56328829489f7142427d8a5892af15542a38afc909b1c2c42649478cd2199c07b493f8dbe32023accdd9127d13c63ac84f115b124fe49988650f4a33a460c82ff061a087c5a6493b864a440a499c6af0d8524864f1816b1689247e107827e8e3f45340d08331127d1bbe2a48cb883ff14040ff454385ba304c4cb8c0e835f06bc2a1406f8cb609ac6a5400980122b74522806f19ca306466a810b8a061c7a037cce9021601bc37786b720ba18445a68c19239233ba377c009123e1bbc56e491f821600246798add183229144b789198a12335221fd0c50e01042e085870d0ffa01ba007c4470d761a9c4cc86930d2e12dc3038437046e1814483800f068e239c19f410b82162fa400481ed00de1c2c21f87fd19e6291460c8cd519ba0514284854b1b3d0ae616e82b917fa2c7c89c484d801e1bfa3acc54b0aae32da085cc8d00de33a43ac87090ffa149c34e84f505ba10fc0858ce48ffb191490547598a6210fc27a806f0d4e0b743858cf30d5e4a8482c86ef8a963372278c54915a510fe0048adc85732b1c2a58c68848b09142ab85511971091656d854f15a5039e070939881074b647f1404581c603cc0f4400980de039c004804506a61c340f281e103b6020c0d88da3238a0d0434888b30e01020e26f868f18410116073800906a601bc02282451cb2149c8c9404581ce0794298400981ce0114004874701060ae491c8093072b1c340f081db06d63df466980f685af137c25c8468836b0c04443408381060114073806f00121d1c35381570d6e135c98d84db0e1a1bc40f081db0dde493c0da91951be6113c33e913d031e30cc5238cd30da639cc16b41b59e7a26fc72c838d091611cc227408380de039c38680450d6e002449385270e8e10a435386f106be06a425e81e103b619f427884a70d2612e426a8c4312323e5c234836b046a122c221844925c23eb422b8611036a037421f930d0dfa43dc041822d1072213471e8e6b1cea3a5404b81bd05863282041d0f701060e5471e8e751d2a025c0de898a872b040c1ca8f6b12763dba041c0831c5638b47128e2f1c72388c1c18dca887f01bc073804500121d1c29381db1f2e0dac7d681e1087e122a0dac2dd1482281451d8a43036a27ca041c98f0206020c39a87cf12420eb476d837f1fe913c607380450d6e249c278867d8e1a0db463244f180de039c022892703c20024353870d0de2138c22581b92742062c222839b1cf6462c35b87472636076c29381a9097a13c47d684890c2208d423494130cfa1a646f6847523c617b478685c31692) (ReplayFast.packedGroup 6 0x4c1c09f43038d5e3ce4396824f120d04fe53f8a350dbe28541918a510c922d12044c13f001e1abc36088650f4a0224181800f0d5e1b0443287a50dbe280c33285ad18690c0e70a8b6322162f2a044c089032e020a044c13f01121af429684c3188107de7628c2f0561022609f800f0d5e1b0443787c910ca1e9436f80891c2a1e0419183a702863bea09fc13f060607dc35e83270106003c35786c110de1f2443287a510ce1a6c1b3819705e62e6c5a882e1129a42f41a38c410c6a05ac6d48fd1274224e21b3cf391192442c10a813d00ea065c5e0881d1a3e2f8a0cbc6a5097d04fe35e8327001e1abc360869b10ca1e9459a88f7119204f45a68b6d02d604fc1e985d7032d0b7e79c88c9042a04f416f430383ee020c00786af0d8221bc3e488650f4a1b7c267836718aa49ec5cd830314ae27146124367801e1abc36086bd064e21bc3e488650f4a3ce44648215027a01d416f80eb164e229c5a342df8caa1e7498482df06cd133e36f8b7f166a3ce44648215027a01d43cb89c516b907de04184cf03ed0b7e16f85c31f160ab2267c6a5001e1abc36088650f4a2d0c603910b175212fe32a930683ef2d0c041800f0d5e1b0443287a5180e442c5d481f713ce232479c83b9027a08543ce41f7980e32a4041800f0d5e1b0443287a50dbe44044648f390a9e04f410a8075192d020e0fb8083001e2a1435786c110ca1e9458388cb18b507de041800f0d5e1b0443287a510621b7c32388b5097e07dc54b89c9212a28220fbc4bf001e020c35786c110ca1e9441888b5152e191c36f8c3503ee2b0a25fc00f0d5e1b04432883111b21e9436f84bf0b66285225fc00f0d5e1b04432883111b222d432380830f4a1b7c51086af0d8221943d285b310d62b0c51d854b2869020e25f8a85001e12fc35e83271abe05ac31b8082897f12fc00786af0d82219441888b5043a191c75586af0d82219441888431736166461284cf041512fe00788df16c612fc59a48df91be2cd2562c0a91e312ace124801f23152a7e0ab815518112a7603a8d4302ae05544b68c08953726f44be8018952f087c25f89e511962a6251dc6af0d8221bc3e483670d5e1b04436876d02d6062412d8b2e89871af419384c2945b27f470a8bc8832b33040ca8a5e9443301c56888c88f0303ac36f86af001e2c9c3c082710c9628ec4538ba49407192c64a8a3b1c2a2e6a4f3c649192d12fe323914710c61b7c35782ff097e3bea4f1ce5b07e23a4a2ccc6470b31273669d8e15150514f629e8c93156516668ad85971d7608541cd8598938b153c33245538aaa154a4ddd2d9200502260448c9889874b6426148a78692229a279cc3d15f2232c53344a7865e09d44b8413f90ca1e944318f39027e23220cbc863101221943d284f3094e38d49078fdb251e05e4099819693672c1454188cb18bd21ae62085b39d7e0e6c2d9886a833b00ac0ce483d8d4242b2245c353091519c607d883c848719c4121441d805a1072210c5010841240608b89009353169456d4833896e20ca4cec6a11acd26663508f1c816b1b7c9e54071816a01c2138c54d04e114d6387853493230af465048b981e222e2420c64910811e7e315879e8d031924340425d8dbe0972121c6e50485033e35780ce887710b421d441d803e10721d0c181074100360e0800c931f1a847c448b18dc622c24a2d1251365008e00786c710c61ebc82a8023174d24264f78de1140504fe02487af05fe3d0436f813e8b330ac44848d4e804727f40118bd70f7e2e8a1cfc39f0b3216d2490c2ff110d237e36388650f4a20c436f859711be2362488c54b183d22f687390f107d643fa434d1c3089921860779102909f42d4304482387520e9452447c38cce30ca030c0b900c11e1e04a8822897f1a6c2cb8fd5097e1ca23c0cc991a822f2c4ce8c788eb305ec80145a18a8a154457e44af8a961992162cac5105109060078664845f0d4c21f41f78d3608bc795413f827e1ebc0b591f5063a07dc16282410f0e1c642d084af0e511d4e52c855513a51cc62a389e2811302246034669888e22f433486d085f73afc50a40898112327a151c2a305f51bbe8c48b6c8d3f1e04947468b93ce155c34f45538aa62732312c70d06a60f6a302cb0911962a2a2f2c54b19e911ae2358991131d15de2bb8af30aa62b9a2bbc5550aae33ea2aeca9d0aae2d622a1cb7f0a022db2286c47108e62712278cc550a1a30d20cec033003a26cc4488273033a03da26cc68b1221130637186df167911ae4c88af0886f2a6c5ab8551152d10ce2358752869f31ec2848a208043008405e43099376155442742b996b6155c54f400f801e1862129c19b136a06e41a180b30b1a0dbc494882e801f003c31284c10d7a223c30882530eb2168c32a8c3b0baa4414622821511fa3c3c4d442538c4a13043088253169e13c400782530c22168c2608c3b111e08a41978655188a1a9c15c86bb088e1a648d789108573003c12982b90c4a13042d186110caa31148828215169e0c244d48c8d1e721eb43d2886f16061792184c6bd0b4608a410a8309068e22440c5834f05ce3afa184c30918be302c324854286131af417f8f391d7e1e8c3d687a510d226643d7886f0f8634e215cc4c10c22003c1298655169e189418482450982189400782530c22168c8828215169e0b7434d82b91351)))) (q (q (ReplayFast.packedGroup 6 0x136c678440192de1004208840508163a8a4e2c23d13a926d620183f7218526ce7828f811efd268e702824f1c0d25be200896f080e0ffc75e496f9d52103488e49038c8e2e0a1e3c033078d10265bf848716b9100648184090802100c76044099d7210248a1494f88fa20da3f4d121129e1fa4760496b9c6e0c547334943928629fa484c9091cb9256e2d980088e43017c1e242e78e420b9a4abc4dd12da0cba4a8c7470c6d1db64b7876c9287121c528472192861c824a6d07902fe3efa48cce6107da397a2ecc5d90bb6177487945d9a0e6176483f49119222398c2039084922310341ff8e5e921341cc1fb90769207448488c840f1d49237e46f905f1caa095482048dfa0d635c481848bb9caa416c1fb9056916b22d412a8ed2916b3d640bd8fc4914f45fc953486b90d63992445d04707ee4122435d08708064242119c5c90465210e8158ef90512418a16cc84304aa0b62421d09b1c1e42fa41ec83d1cc60fcc730483d87f6103484547c98f923992413ce65211a0fdc84847e9880645b48a147c9a10e0fc484647b381c203c40f54797a55607aa3c9c03d007600023c1ce7707d639e23c0c88b0f051db64f6850716dd1cb608c939a8c0b240c30245b38fd216cc9718e8c8e431c8428c84ff14d91c8654085071ab119be1dc849a8c7b194c905460b89360352302ce9321fe0fdc87845e5a6a2512479e45b5890e34822d9cdbf07d63a1a2d6c95121f91666168866a8a5b2a1c0b58d6089e70ea43378db2899f4124746825120ed130e8d992f486470c8c2f28ade843308642ab8910897f12fc2ab8549155512fe553854b177112d625a85570a922b2a25acc710a962b22257c4af1576151c55b44af8aaa152c61544a792ae34b42a58aee890b3b1446089bd0032080c050805f071231844da8e42886b0b6c38043818dc619921b0c6e30cc50d2e9708e5c864719244b5431b9ad6152c58043038a2e14146a942d99d163a5431e8e6a84ef192c5cd4219956a152455d41899586152c6264165869605bc18d40218042113a0a0c6df0b2e16d479f872882431b7c2cb91be8107194c0b290d8802f005c0c48a8a80471abc36f8662802f005c13b8022802f020c0118189002e1abc00786c310ce13d43d9864b086a2f9c10a8bb70d3604842828a4b1a3e298a090ca371a3e28f200bc0230312005c00786af09ea1af418185051396048416c40178282062404180230432005c75b8a66802f1abc00786c310ca1edc00b82111211086600786af0d86219c34d8bbd0432293468f8a7084331abc36188670d36005c5038d1f141905060c4808313e228bc5e789e082431b7c35e86470cc6152c305850514c5020e0418023001e0c8c1b0895b0d5e1b0c43287a5024235ec52f41218d7a1e4a00bc6af0d8621943d288c917ce012443187af05fe3d0442186df0d36191c2cb93bf1faa086409090950cca21640a0883d0a960e043908017096a1f4c28283ac86c30d8421aca050a0a282a1b0c6af001e1b0c432883109ea0bfca5e813d09ca0e6c46c8361077210d441e8a4b0a0a28da21ac9d10a0a272a1b0c7a50d7a13cc28282d88647008c28e850901061abc00786bd0d8621943d2848511962b5a181c6af0d8621943d286df09e6191c7ea839b09ca04f44648ab9095e30e2041c02301060624181827682430124361886510861b7c34d8597277e3f5410c885902420e0498f932286071abc00786c310de1f2443187af10ca1edc3d2883110ce13d434d8a1505fe3ce44648323042a04f449384df09ca0e6c46c8a850caa0efc1b082df1436287c17dc6491a3d0b7e1978697094e09d411b8e1906790626011851d1231020e51a80230a3a142464440238106003c35786c110ca1e9401189e903120bec4fe41898106008c51989e90312275c00786af0d8221943d282df14ba35ec62f42df8d4e020c0118a3313d2062400786af0d8221943d28c5f011226cc32a93070106008c51989e903da06260c48e6d1445062600786af0d82218c3d788650f4a062462f8a5d001e1abc36088650f4a3ce404489cd042a1a9432a930714fa29cc37084ab086a209c4d141899176003c62f8f3911920c0c0448215027a0d1c541879d17f20efc4da82751289008e0118083001e1abc36088650f4a181462f40238312003c35786c110ca1e940418c5f1c2a008c516910b16c1008e00786af0d8221943d2808318be3ce410a8023119204f403a818910ce1a6c40e84bf22162fda011c189001e1abc36088650f4a020c62f80231702442c5f841898106317c00786af0d8221943d280831c2a350435e800f0d5e1b040c488650f4a21bc3e484c3064e0b7c0418b888987003c35786c110ca1e940c4886f0f920c8c43380830d361f8426180891a2e347c6ba44c38312003c35786c110ca1e9443787c90646020c3f088670d3612fe5ad8d1f16e90bee8858c5e8313020c6574089843e3ce2041c1890112020c00786af0d8221943d2869b13b242b452882fb14be35ec50a42fb942a0bec4648367842a04f403a4189811212fc00786af0d8221b43b688650f4a0d9c0c488cb22162ac225fc0890106065c0f643a78d4a4c1a0c4cc1900fa06240b58c4086cf2a844658b34827f17244de40898112020c00786af0d8221943d289eb027e27fc8858a14827f1a9435786c110de1f2443287a50caa) (ReplayFast.packedGroup 6 0xae42cb87151fa90c26184866487032cd435e8353224a155c32d8b7716ba2db45c48597223d0d864f18b330aba12fc357836116750d5e061859306ae0e0435786c310ca087c3d2925f142e3aaa1c0c5930c520d5c4cf86af070118a63268c248703086433143578b2603b435e80c30c520d5c3f0865b0c7e087c1c0862f0f750e061a99125070118fe10c8c5f0b2e310462689f3095a18fc40f850a8b27030c0768c5b097e1abc3f0893f0d16198a2abc70d0e0a15ac2b68acf0ad112fe35e83530c5244941ab865b1a32357c6bb8d8d223e166c6c58381888e164c312435786a644943868cb30e0a0d5c2b58ace83a3415459040ed81da030c3ce8bbd03a220e482a84bf07022c3a0e8c0c3177a1e7441585570d761e7435e80ed0e1a2e6c10e8c4d03a2300c561818d064a40222abc0c3177a1e74076880310da41545878b1d162a2a443718557133121b6401883981862ef475580ec9007030c5de879d100620ae3578b2516522a4c3718ed690071af4061862f01da2e6c10e87bb864a41323cec6bd0f3903b606186af1706316c0768bf28f3b0d4c4a58629255a0684018801d006647bc4a24629864a18a238ac39b133919ce3f086628487090c33986628bd3259c5f94569864a0de228ec21b20790efe7f68590876f08fc5058e5086eb1a4c54f84e285f700740ab846885bf1c3490540c38186147416f419196c62e245ae8b7709560642129c8c311fa00dc26d825285bf1abc007911b055b168473e8662848b168433140cd8f76313468f8c2481871474061800f0d5e1b0c433928705f5030e28e80c3002e0dd42b482ff0d5e003c35e86c110c61ebc12286551d96482406682df055903360668a9f0f390b7e76592090d4a0edc1df88c305be1c542e086350d3217d42f485f71c011c5690488c3220a30ec60488fd02aa094a17dc69b1b0a35bc17d8d12848b1abc3608867048a03ac572881d0d362fb4a458bc086eb005c12f8714855b0ddc15982ad25c22abc1bb83750b851c5628e89ed0186283c00b45698a3a308c61286af0a3a317c52b8c5f0dbe262c62a451d8186079400b4517829623544d686c088271ec44da4409832a52c2088c1110565097e32a825e8187030c32a801704bf1a948da42458d5e3c8488540ed8d8621943d2910a818703b4061800f0812207412f8413145a147428b82dd048a199228ecaad1776155c33286e117b9104e24d86c710ca1e94885897b17da2ecc5e091a7090e379212fcc2304bd1026061849b01da003c27a86c710ca1e94204881d2216104c4bd8bb31782121c27a86bd234e0c946e8441381862fb2204c4f504bf1a6c00786c710ca097c55e9115234d097e3728c5515862e6c38a8c2481db030c21b800f0936200c0768b7f169a145c2048de50cc903b600780c31006126c21b80170d7a13d436386af10da20ac5bf8b4d16ba15a420491a704be15646f38b3f0c4a18d2061c0170e261dd400786bd01da030c9bf86af08260c94a378a2122162b0c6128c19142a02a450f4413966a2a84209814513d5104e35794b1166903b607684130d7a0c94112851d122e28ca28ec9eb169a2d745508b210a3a2b12076c6af002e003c35286bd09ea1b041928865044a1e94510917701da495c41c910b13d6232c5504839966a2854620816b107128ce8258e8f04b642ea067cb4d166a2a8428e80ce84e3317c61a8c550dbe09c248bcd4717551e4648b90a7209642ec0fc8790815f03fc0574a2f8ada03da516c21b17cd28865cd8ab1119627fa092c1c50249287e03e8df4943b1e040044a0994122e2a481c9031711286e4b1820c84bb196c12e46798cf22fba506ca77082e294a238c47308e21c124b5c96b1d39282e11f8e61049e39e2504cdab1961281e844827b2299030619b80c0940b03bc8d342a380ae0a8a2d0c5a116e127b640e814313d9278e4f18b82841f083c28a4a038e1a0d5466949ed98fa09024f4c9e915fe152457549e98aae152c686434f869e146c2808a1c93c719345ae49b589d20c724cdcbdb0152340a429d14920b1200e590865116b919e64298b988b4315142a78b5480db1b0c33188650dc219e4371893f106231d40368c7086af1c3407880f306ae200a18dc5a106352626386836b23261c0a4aad2c10f7d1e0e4aa89b50f0525e66cb86471b21233646684529153266c4c48979115122f687890e713c622f2430c8610011279e1d18a4c93c31a7497343ab875634824ecc4790dfd1f162939238886b2f3467f80a915ed091e123895f08691aae8af82350e0115de0e6870283a7495c0eb870283a3068c0e881d30e050c8e4a18a44847308e4355846a84731a6c82786c10aee1f144328867064500fe01f82389363323c7a246738ce626c22f3c5950bcd26164c2931084f703c413d8ac0909f2abc427447588ea05ec6f649c993922fea2d4ca390b5229024bec97d08a11dae7588452892727646c841878ed6061a1f7c3ef208a278488e83f3222d0fbe24983ef22320fd488949e187fe0fb489749d98c9a34824ebcfc107f638824eaca510c9a2a124d8c69d1d8519d67e3867492f325e44c489b109ee266a4e6c1b708a50eae1d58d449393193c6c84911a3060aaa299c6371bb214ca16cc2d91139218631686048a6714cc43042718d5e09c2435c91110d525be238849e8eb33e643ac8ec08817)) (q (ReplayFast.packedGroup 6 0x8d454247938f26020212bc7c30fc23acc12b8e608fc3098412a908e8f87433c73c825920cd1f06035809b08c21f623ddc0eb04f91ede7458e910a7238f23cec5011d691e4604982308f071c4c9ec41a7834e46ba3b5ca0104d6289a3acd131281d1c562f894488df31164215887e8acb1f2c2b244678ebe1f5427684671c8e09e233cc963040d198e331867913e116662cc86f90e2a093c50584eb1c411c5672884eb1c3d1be611f825b04aa489a362c1cd039e39620bfc1811a6a05fc799467985c227fa331c2e1146916662cc84eb1f623b3c712463f9ec239c40bd8fce8c3f023c8c580e11301180e07a92bc8bdf225c554818102fa38a22dad2790e5516b667c85ad0b6a05f40c08e2504ae38822dac8b51cca095c73f45ad8eb205f40c08e368b533e2c44682aa878f00741e342a58b520a943118d8a8b530a945c34111a5c2044404745a792524bd213dc27b03424222167c2cf11c11666505903e8b272404426455d8fba3cec470455787ce0f940718f948aa738f480e83f7203515469a894490dfd14ce2d68e9082af2f042438bec80c3055c030452d80ea030a286c47f22e11326839846720f5130631586d6897f2e0c1708bf2896b257c48788e0844f344432a85a7044e174a197c69304520cba257c1d509c111564348782889b4fd4859920f089910de02b8f9085130a2484e4433932e0dd2204c5510a8a064a1edd2cd06f10e6610f8d08871b0b845cd4381870248b45904381843a088459a43578ed6126a000c001191e0a347ae4235846a277410f89ee86ab07541c8434f8dc61b7c5114303811623f41dd815709c900e602b803885f7470c42e8452859b25c426e42439b1216d467940618776018211ac22122c1044e970923b02261152101c303059906d605b82fa8337028453040b9806e005a049c0b91b5d00de5f2818903ca0d5c12180930cae24cc43281b507360ecc1dd8961106223643db818906ae090c35380930cae02ec62f82350372062c9c588c11d8a099c10193c3006e066c6424235827a055411a8036836b06241ab80931a9e06d44de42358f4a317c472821f237208541588275167906d623692f4812706240f282350312090c35383570e1a2124049834f0d76090c1ab81890d4e1c344248093046a0d3c34781b50d8e219441881e103b60b7c32286bd071a0d542b48599014d0d56238838106a90e362d7839b293e23648c085310a5a26ea1aac44f036e138a1a7c70d0e061c04244847f131108d60c481e104861a9c1ab870d1092024c5238235270a0dac1aa81db05be19141af86bd036a1b1c4328831071a1aec286834f073237dc22782fb073616f446c8531011a085451987908733062435e81b70f810e3612186a703120d5c3868849036a0dac35e85af0a6226e21a7c18f13b106d635e834f1cde19e40da8c22870303d40c7838d0e090d8623d847d0e09090e35e82430b5e0c942994357804608545f38023042a18a4357915d0b2e317a1a1c0351b91090e0f2818884170e641a14189802e2f940c482430416165c36f869d0d5e0bfc3618fd510ca0e6c8b5418984161abc32386df0311090e105824306ae40445b143578d5e191c36f8665296213247ea42438416191c36f83608417090c1ab86a70f8e082a1abc3570d5e10221b0c4af0cc90d5e61a8ac30d5e31343628a148487317c82a8dcd17cd06260c48662841716bc121862104162d72121c243061208545f34243984a082e1848215048619341058f2484874ffc3268309042a0864121420b8c3e082a184c023002d0ab62a98cd7139d09c641185a8848b137c4b28ffb09b906be1dc8956811712dc04541918dc24e1a0b9c54b035d050e02a817281db0b24219406d8d42180a011c14306a651040a181910df201b400780230d7a23740768667064a17ba0c8c14306a65104061800f004601b40a1835303c20d1c38686bd11ba291c3f080ed088e236c23d8245046e1abc0c842458c6e18220c8c6c310c61ebc0c889070de9064663e866481db050c1a980c3001e008c63e87e10d7a18bc3ee81e5064a42ac0764143801e008c386819103ca050c1ed86672325050e35e80c3001e008c036870d0ad20bbc1768191048a31f40f287e10c5e3cec86286a9055a0c24354814310a5091635e806d0e1a15a41778191224a091435d83250f85091635e806d0e1a15a417681910cd6431423f8687115e0a6c8da419181861f8400780230e1a1c0435481e5032231f412281910186003c011806d0d7a1c342b481e50e021aec446862f05de09c4184d20b054e0bec192808d1c3509c600782708323003c011806d0d7a1c342b481e50e021aa4348833d05360b7c0a186c310ca206c0c880c3001e1af43868701004615a40368691067a0a6c0f282df04e3050c3f0866504e23aac851406d8186003c011830906ae0d4c0f2806c86af1c3435e856928e24b1c2cc86bb064a1222036c65905be003c3578143177a01b2184c0c3001e196416f835702861af4184835318fa2ef45024357801e079401143098e1a15a438092ad258e1a1c98380a681db16843324023818603b401189e3086e199415cc6e10dbe2dd2011c0c30fc203b40118eab018603b462f86df157a1f84332402381861f8468780231b1903b607680c306ae278c1b08b350702130418486af0d86198c4328863096a) (q (ReplayFast.packedGroup 6 0x25340bd8f5109b6048c0e6906f01560394472806701fe05740d481db0e4630bc8314169802a214a0b1c85d0121003696c8fbf001a41e44a6817d1cba493c7a8400d802a41c405592d91f7e019c77c80ff10ba37149848e5d02f63d4402e936720de058c0f4872b044606a42c0858d201e1bc483d812308ba0034391907520c60e24165829b112209f20b1c01520e24b647df93091cba05ec7a884db00ba05a40f2816282d302ac1bb92d91f7e371442e801520e24c2472e817b1ea24d9c83781c300ce3be407f81eb035206c4378900f024605a483d845d0e46418c165829b0f7505a607f809510ba4d34839845b0e46418c16588b3031e41fc83a82c9245e509a055c01520e221740488e5d023602ac099d2d91f7d02ae09981a91df2217400a90710122397401d906501fe05ec7a8805d0362403c0de816920fa126420792690e6a1d049788671015640ac8318283251505a626d8ef902d239740329065012a0f8c4e0907f2056170c7e641699cba3be42409073121205a43a586310712175c21d907482d3419477c85c90b8a40ac2e182b3162504ce42e801520e2024472e813320f225340c08f5102523ffa099c85d002a41c40488e5d0266056e03e82368267217497b907b08ba056c83e801520e2024472e806520ca3be407f8095090204cc48483e320fe0af40b48571110622843c38727050640ac21485c90fe105a60f581ed03760d7c7044133807603fc9348a950e761cf43d087f9092204cc24a415b90ba005483880911cba04d62078236826715c405481ed06be0baa08dd079129a06040bb8f50814303fc77f80ac802b217400a8403011e397200acef908620e6c24088c3023600549b380a0802b239472e806508624d9c00a8283273a1d243fc887f0ae216d41bb8283273a1cfc83788e51b8a04cc49e829b0de104ce83780ff012a04ca00ad36720de239472e806501fe025442e80150352250439f82f5056a04ce41681c3037e20f200ad36720de239472e8065086203fc04a885d02661fcc17a82b5105a00540e181bf20f63efc6f7900e826721fc2b88796814341bc04f80a1014644948079063089e0cb449a411b9186397477c906502661f444618e5d20ca3be408d813388621d0c3fb885512fe23fc141828720561fac83f411ba0ca39740328431008e02549218737119e21b49d485c304b604cc7a8805b023604d4839817700ca3efc0ad89910e2a41fa0adc16919a904d67a8837d08b60f5c76d88ed075e1ac425e859502b605dc2db81b11f7e20ec80781bd1322179a08dcf5100ca00cc08d812902563efc80781bd132241fc2b1907306fa116c1eb8edb11da0ebc358859d0bce16dc41d41339b8a05ec7df88f120e604cc9478033026a17d41f248f186fa0ebc2d78889251d239622f845d20fe26dc83d48db90ba023230ac4310c2923664618e5c91ab4b8477c48c390ba023a099c133251d220e0e0888291771cf43fc86f910d122be22c907490bb217411b489782ee3efa441c1c5107900fe72e85c3007e40aa436c8f1119d21a68e1907490bb21740718869265a41c2434c11720ee100c0878e5c90bb045c83b890920e60fac429d30920e12106901897f05060a1c81587eb8fd6418a41ed00f27423efa41cce4b25d9202e22d8103091e1fdc9218737269d1df635187090cd912ee9068b17097500660c7857500311bae369839d11bd07c636281f08a7f1ae4297453d8d721b521d3c53d14722b540a28c0c870b0c941ed41fd95322cac0a289e483ef202c4598da6827f19541d382b7125207f409f89a903ed07f600c811703f907de15b8929084d04fe15b92f5027e07da15bc6a50f8d07f62518018829b0bfc37086a100c61bac43a91f9056e0e143d691ed061a14fc0fe8049029906760ce80f703421df2418c4ad110520ae32886a110ad209e2ad854505150f2e0a48c0107951fb62e483c08f3f424486882551d7116662cc88de88eb18dc6ea400188ea00044d846db803e4dd2359c83d104d143e849850f18ba425c5ce454d81aa08da287cb8518ba2fd2260c6a50e1a4c1218ec6b90db508de11b8cf3001e0c7411b801719e50c7611b8cf300121a943869305018608545f38c18861f245c75f42dd8d721302131c2630caa48342d1862b0d72181c44a80f505b646bc6f542638d7218ac2d189730f3e0e1c4158606846f306400482ff169a29141878bb322161e8c3d78237106233b211bc263191a08dc63686b7169a00241878bb322161e8c8f687a9108e0d4c9028a03127233bc0c582dd0ca632ec4208cdc861f1c24351895285bb25cc9a6879e84c72d3418e8bb3061e331c35082dd04c6442c67287ad0a9a2bb4375431d8d461c244a98008861f0d7c11b8c6d0e1200245228be90a4e339466a810b15ba3b2c07542e18a9a052428783630f4a1ffc1874237801208dc3158ced169a30643848a450d6608f4180800905c21e8c3d787ec846f2d3460c830106561adc38480090d46291417087a30f5e335435a91f502d60d1c18e8f7d046e08f40d389a119d920c611e86b30fdb1fb418e42e19c2a20c4663426386be306435b80092216086c17085350f521844315878f04c633b2418c91d1d962eca187c30f0d063eda415c895103f03d49964803913e002225fc4bf19591f8645d8e53081a0fcc72847c387e6384c0be8e2c846b) (ReplayFast.packedGroup 6 0x23448f58ef8811b00fc83c800720e20fb40464007824641dc0039073007e41e48fd8e5d07f600fc091907723f63974023810d1df2001c839805d20f2002c46887330e721d7c40a8181097a0584094812b1f7e403c275883e830300fc83c800d0ae2002c7f988968247001c839803f20f20fcc046c18119a9001e02e885d000e023472e4007800e0f8483b4007800e3be40438429085a048a043c00b007e41e420688d10e7a1fe439a874101f600342b8848f08be116483f9075014621044729064800f00fc83c80470016217486082e5021a1104214907720ea11641a58e5d020610340ee87f70fea1cdc3f290370102021c815800724920a7420d849907c60b621a5c05d11b50776023810d20ee2174172803f20f200342b88103081a077215bd07720fa05a62378c8a807f05a41a5803f20e2017426d8387256e329432982fa807f003401f82b68697217400680471b8a43041728657069636e483b434b90ba011c17290c102d212041a584db0ef10d2e023815c82d32174006921f1cba15c40059073069641dc484845b02060bac83884db069a10a4405848f0bae1fdc39b816911a240dc77c902b089617247088632869b0bac8388103008e00342b8800b10ba3fac6528ef90712234483a873d085a4d921a5c58b00190bae023800d0ae2002c08d8d2b255221fa023c047036e3be20eec429088222bc2474047a49e011c83881a9001a06c40ee81e5201e225c00581bd05d616142c5907b20f233f43b08771202e14e48b7907485d7397407d8065012a41dc17582bb08b61164434907285d741dc72e80fb00161cfc399942711a241d48e18908857706f43b7882d28420ad41a6832b06ba41ba023c04701f6493c72e4047801a21740239079243e06a40058e5d126e0ade2c59076808f225c15b84eb09d241cc83d81b1008d048e20f9074808f0e6c052800d008e16148e1844e808f403c09181bd001a079402381a9001637146e18dc7057602b439f876f0326508420f9075260e28ac29b864513050aee218842f20ee0e3c83a42b7801a011c0d482bb0fb61d1415b8941015a41cc83b82e9885211bc171c85d093d0aee0058765107e06c480742b79c0612cc83b858520f50a9e46880fb26e1021672e800b010a234424c8e1b24923be2111c47f01ed05c63ea875f07aa004c0b84169a0fa0f3472e800b24861cdc4688081010e3be400384991c36217c2ec82d124d9046e42e842908620b9477c403f823608da006c03f001a0e7483c403f8a560036005800d20ee00fc83c822302d228fa0f4c4e9054d05a60f4907302d20e1c0069077007e41e42b982a7a69641ea0b4c0cb1cba003483b803f20f207a4839907102d2002c13ec8bb1a55088e42e83ff081a41c472e805d011907a601f9079001a41dc1f98236838311742b98f5a8303139c275907b25323efa0b4c573238e41ea01fc169085200fa0b4c00d20ee136c838811b097a002c42e921f1cba010469587350f9e3b6c1d6907306fe21a208dc85d0806034e90f8e5c8197217490f403f801a41dc005832280774734291400d893600ec006907307c2371426e868f0d2e4ac2006c03b001a00fc222920a81570fec27591cb11a100fe83c800b20e24654178817720f6403c7df84e918ee12ca01dc429097a002c72d84db1cba41c4020803b20e622b476d87d30e7a23440408ef902024e4c832403b88de4bd2006c00b001a136c21c907920ea465483d82f1201e14e45378a3d09fe298a006c6ed25ea11b44e691b28017230c72e811b10ba003483b858b0016009667381ea8017003483b858b00163be44618e5d007603ec42e81a90b4e128c24d80f508ae11bc2368473085241cc83a907f015a0e0c3a1873f24861f2c012841b20fa22743dd82b712a100560ae8159025e1372005c34b001a41dc01f843d20ea112421480150366403c0db8f51023e06a46e2817b03023efc83c88d30382075c2b3938b20f641bc83284630a720aec080800a807f00fc006849b20ed00fe00a81b71ea2003483b858b20f206041a54015801a41dc42e92e11cba00540f5858b20f225340c081691ea100569708e5d00ca003483b810d20e206ec0e481cf039a072c807907b20de3efc04b817b1ea24e4c1749065085210f408082bb20ea0dfc231874d06f50036055800d10ba37141be82eb1cba0ddc42e80ab04460df40f4827d0196034c389835f1b8a0034175801520e60a0c8bc9333054e41942e182e3007d0df600692e1002a41cc0e58fbf039e41ec27684811212335213ec2230156003442e8dc503be0bac72e827d06ef485c7c88f51003a05ec0ba8fbe84fb371442e800d0156088c0ef82eb1cba040c389835f002a41cc22d806b266645e481582a1054e09f2175c1070f2a1e12111c00d25c2217405581eb03963efc0f6800d1b8a39740bd8f51101a0ba2055c00d036e3d4411180aa838307040eb907a85970d7c72e8103012e37141658567271641bc83287230576418c99784990b86172447142cb80b22174929844b205651aca0182a104fb41942e18fc320c5088e970800c802b0034970800d0902397400a80ab1ea2470c072416980aa4702072d21725f60ba2055c0ab1cb90056006885d1b8a00547a880ab82f604ca00ac2e9036e112c8bc81cb15d22532006cef9001a0724807816925b23efc00a90711cba))))) (q (q (q (ReplayFast.packedGroup 6 0x1060de8481000e3d4408e800520ea41cc230806b0136002c13c907b039e4c2472e8909007a020416582bb0e6500ee1d780278b5e0022002c02710ba001477c803b08da10f40b3403ba0ee04ac099845b004e034c005803b20e2010472e8d2b0e661d7c39b810300ca217413c907b0b02035c0c7900f056a025c0de87d880832354002c03b000e3d44002900f0356004c7cd8041238622b2020c00700763d44002900f0356004c7cd8e5d20e2012c00582a708520232002c095004e001c7a8800b27423efc08e800520f607140208661056a470c83984c909da48c407d80fd1cba4dfc8324041804e4e847df800520f6001c7a8811d007641c4005907702560fac22d803f84f213b43b487df26ad00ee01380071ea2002c01d8ef9238641cc0439077002603fc0d5900f2612397448487930e664e847df8467000a41ea01dc05910ba1104a358389004e0f0c4128ecb007641dc2368589093900ee42e844100b202fc1c483c3097a001c7a8803b1cba00f40d491c320e6002c1fb810301021cd491280cb02a100ee02c88da804f021477c803b004e41c4220841e804f00fc0d480270122403c02b907b000e3d4408f80851df241e4005932300821d5a01fc03b010a3be4013804d00ae41ec83c80071ea2002c42e80bf087a1104272907720e20ffc2b984c7008e147c274803f231a3efa023c0071ea22044020c75f118a029201dc0851df2009c026805720f641e40038f5110ba41cc273803b017e10a421e844120ee41c447687cd1ba500ee02b907b20f241cc27380071ea20244807811f001606a4020907122de41dc0968cd4804f015c83d8091201e021477c9079082a397401380af020241dc832843d23860a8c83983fb007606a4023403b89ce001c7a8800b021a0c2483884c7007612ca052d2291f7d015e64880851df2015c05d844310ba37148bd4057800e021477c8c9108821394838885d1ea20244807811f085210f483b8057017a06a4005907926461d7439c8d2b11b1015e0038f5120f2131c02583ff0016013402b8e5d205634ac39a87cf244a0ec45ca81528123029483d80910352046a048c09120ee41e40428ef9014a41ec23b892320e2001c7a8800b018e3efc08e93230eae1f54701812a818f029483d8131252902960428ef9036602940428ef9082a024483b80af20f2001c7a88107088241c427284c715e902960428ef9082a024483b80af20f215cc22e80071ea2002c0d4810708521104838804b098e0ffc052848f0fee1f4440983b103121492052c09120ee41e40428ef9035210540578107088241c41ff80071ea2012c21487850ae611740c5800b0192031c0829065014a0a649248fbf20c640ac27481f9024a12c40b940af9cba040c0134091810a3be40d98d9c810b41e40038f511186397407d8091201e06ac1d08085002502464618415012241ec8ca84151186024483d8e5d20f2470c83983fb08ee03ec83b8013035237bc8c98fbf001615c4057907b0237249401991a2815f116c2339296814b37bc8cd93ed2319024672e80fb004f41e483a80071ea2397401e800b004e070483b407f880e08da013ce5d10ba009c83c80071ea200f40059071080e020439987d5096601fa009c0071ea2032c0099077000e3d44021800b023641e40918389025a02bc72e82a711a221ec2148735244a054425e93550506029442e8091288e210a096c3f30257470c83941238236004c00580071ea2010c83b907920ea10b4091812982c63972091c40d054d046e009907701fe001c7a88043001602bc72e811b20ea10b4a1382a70e862424207875b269a41f40a883e3097a00fc79e8528823702bc8e18909046d02be98480128143121c11b4013a0ee001c7a88043014a002c83889410e861d6c00983eb20e6034c8e18151089e12f401f8942802741dc838800b000e3d4402180af20f2004c25e80a120e600fc29540d3800e3d44065c11d023e20f2009c9410e861d6c07f80430c2a004c0a840af92821d0c3ad80ff098e4c8c00986148143116c21883eb0141024672e902b001641942e183d0810f10e4043408d800e3d4480781ab1cba03ec005885d20e224dc1d0907720f211b40b3408788da0b8a042d16f20e101fe1c79072808f001c7a8811f001645bc83880418966315c991403f90ba00fc048803f070e15c483b80071ea2002c72e803d020646bc22b804120fa103c5cb4041a0ee00fc1c391c320ea01048d7847b20f6026c891907f08ae03d490785d71cba040c0038f51007a01942b8800b10ba37144e080ed231e41bc3fb873700fe170c04280471df1021605782832709011ea08938b05f10106214842d0786016477c403fa0e215c483b800b118609f472e400d9a564aa437c4007912e0234839800720e200fc83c8047001637140068033025a04bc095900f010e032c72e804101a641dc0b480850e661d7c0f4883e81a7032c72e800d011a41cc00390711b8a0bac22f85fb20fd021e097812d00660234839800720e200fc83c8dc507fe101415b400d800e41c401f907910ba003420380d2801b001c838803f008e003442e8dc5024641ec2c381cf0b0a41dc08d924f1cba021c1758ef908be4304172907f266622cc66682cd0285048e178900f007e41e40068571001621742748cfd0ed21d9440b87390a3e12f406980470016) (ReplayFast.packedGroup 6 0x266c57d40c78f0208da05ec5b3046d02c64c681891131026e6a180c2812f11ec4a7401f803e079404b919309ea11fc173923906d6238204bc1e509ea0b9c043d23906d6396200fc4c1142a007c54780c300ab0854187401f89ea1a9c00f870d292623a200fc4f50982139426e81d5002a1a4c34b801f0452016c02a804f01861094503827f01362a3404380970ed63c0a04dc4f509ba1a5c503827f0d26174434786a70e1a18ac25a82d303a6026c06a872d14d616644f5409b9396026c50c8bb3146e2b8c52140af8c5614f2055c6b70a5d02963748238813f0e9c20c83d322cd026e51e8a43082e28da04bca0d151902565df85ce812316942e9408d8ca2215a043ca531fd2276a042c5d9198502062aa851680d7079c0ef8a03088e03da032c7290b62132a02bcac7077225b41ba404d931a2c7a023c00f18be015c6018047186a3134255869b00ca295c0268ac3031a1abc361886510364edc31d862680cb011c61a8c4d0a8e1b84332405798be011c02b84f118aa003c61a8c4d0d8e21943ff889300ca01ac026819480d7015c6268047186a13c400786c710ca151c3708e8080cb011c02b84f1001e1b1c432881b002e30d46268547095627cc2854057802e01943528713260a27cc52b8047186a31342a384ab0dc21a6c43a91ed0a15011e620804700ae3152023c3bd189a1c2c35780470d3647dc433806b18b61dd4066406b808e309434d86291a3d011e02380658172316a023c653008e482a02cc6ad001e10843ce8481082a475a02bc1ff1899013662f8995027e09da023c70d002d010e11e800480830144088403f8c46404201dc1cd20d9009e596821d1725004e116801317e6316c194803a802700fc013838100262f9c5cd4013804e00fc0208381045a0bcc0218c07071a004a021c027007e4152020c1d1166900fe013822d0bd25004190803b0c423da44f585090ddd00ee17984bf0a3a2e0a013c2f3141208b42878013865240f2006c5df0dd6170a005c24b0d762452003c92f23be34ba002c005004e41dc006803f20e2230c72e885d080e4a9483c4005804e41dc00688c31cba002c6e2800511a246c477c4005800a41d4009803f20e20dfc0038f511186397401e87350f9e00ea009c02720ee0ba40094027800a41d401f907106fe230c72e800b0206100c21580271f45003601f907111863974009800520ea002c237847b20ee41ec2018d2b001a3354399855b0ac900fe0098387235e448c90792d9002611ec83d88c31cba0f8483b810320fe175c032800520ea3efc0e2803f20ca0af4463403fa0fe004c23d907b1186397408185d700ca001483a809b007e03b4837403f81ea4dea009d2d920e621747df8041007e13b4275907b20f24bdc0d492e11df23e6c009403f808200fc0038f511f7e0474002907520e60e0c230806b0136011c3b087e50e8223bc20d804d20f614e48078057035206cc77c8043015a03f4058871920ca0a0c0fa826923de418a02bc1c924e60682026d073000a41d47df803f009a011c3b087670f7a1d043b88dfd10ba073c02b88b320c6020402c86fd20de021480781a1169600740198944810b0b041af81bd065a0d42040c1a9010a020480740858352001c7a8809f036626dc77c9065008603f40564081839e21744599063000e3d4408e935b0dfa41ba02bd073000a41d41c184611f7e00fc02683dd008e1d843f2841b0b3623bc3b387bd1bfa01040038f51023a01ac04d885d1b86371c83f889d0cba178431c923b2056012438c81fb00ae14ec8074059839e2174042405780d6001483a809b000e3d4408e838300921c640fa81cf10ba015c83781c300b20204042c1ef11f6160483b83f320f102060038f51009248943a0800b035206cc0a78ef9042e02c202cc35f06a20cac9b68c1680af0cec4ef4047800a41d48398fbf007e0e0c2308041000e3d4408e806b0136002c42e8dc504f220fc8cf907b201e41bc91d902b0092011c20d87e70e3a07d40fc906304de501416a833b23b60db41b786fb12220a84378404790ba027c26880051b8a011a026c0071ea20474002907507061184005885d1b8a1f5c3ed87e50eca106c13c883f233e41ec807906f013e1344023c89d04de501419d836f0df6083a020cfbf20e6001483a80071ea2002c72e803d0082011c0268dfc808f01040038f511cba00f401f8fbf023a001483a907307061184035809b001624241fd90790bd641fc8ca907b038a09e499c87610ed207d43f287df08360f7444e865d2462040407d90651df20a648f740419cba00fc7df907309da41ec0209195121101060038f51007a001483a907308c2002c8ca90770206507c040403f800e3d447df811d000a41d4839846100162174214804120ee011c838842f1df21d44456803f12de41ea026c7db0fbe1d9439e8e851421011e7df804120ee10a483980471df204a4002907500164e3c0559078808f3efc02090770852001483a907308c2001c7a8800b1b8a04340d9900f037a011c83291fb1cba00f4080804d271e41e2026c3fb09d602040b88732808f043402c88f509410106214800520ea2174216842b1df241c402c810928d615ec0d4900f0082040c0944041837a001c7a8811d20e6001483a80410ec21d8c3b887c103260ad429c907b039e201c23f907f057a0b0c832829920c5)) (q (ReplayFast.packedGroup 6 0x53a00fc049142a009c01288c90f5220d46b1823d19aa18741cd85b914ce157491c930919aa026400f8e0707f63d5200fc01f02b902663518f592132057436583b900b100966b18049047a009c4e88a15027a052c52a822501a2044401284e5021a03c477e81ab2026072404c40f1849a2214446812f178627da068c3e5241e1382012d239004e335402489d1027a28540a58a55044a358c11e86bd01a20444078836b25b246547d2816113ae28443b488170a4215c401241618d46092c3d984e51d9a1b9c8bb411199aa157435940f199aa274409e8a150296295411286bd2742026407880f30376092c4eb8a110ed2205c9c0852081a3038412581170d6502668a684de809333546b1802700fa044411e8225027a335491c836b02c609344958249110a092c4468173067a00c40fa80e101e203d40cf928f0bde43dc6de80d11d5e38cc0b0863f1caa39141e7811d01320a14024872504d9034609e8cd502fa2e4480a87c31c3a387c1428e31065a03445cf41639cca05f496c8e20829f3d5c7ac83ff1ea504466208cd500fa358c30e823d05fe478410f81110e221dd46af411185fe335430e807d047a478410d8bd882074c2492784e48083053c46f402780821c4401386d50d72358a013ccd50c22040c11281e51b7a195c329822d022201f40b885191caa058c0138c3c82c7087c0b1417198aa35548088d50822328544fb8a67124229a2081c1e519aa01046b1862b0206285452580cb14cd040e24d8cd5044a01f46ab85191d72121c68040418e221a8c2eb8cd5020605c4318813f0caa482c0209177044e092408841718e221a8c8aa817103ca126a0b8c1572612155c1f741578bfe483c200410383ca05c438885d70d1e1b5431893d919aa3104535807d093606fc5e881570a32040a0dfc61d043608f445f910a82e3335491c8c4114d601f430e81c1038605c40df41c389be335430e85d70d462f1411e851302923e647ac86cb1ce5070666a8c4114d601f430e813d17b206fe10d83130f521e3c11e82648223126c11e82370bae0442081c1031d7106b6892818282e304f40a48170832742cc435418f80862da20c6c88928450626222849a830313e479a417f8f92246420383fb210505ce1f283e7006a18020b8c4df1a4d05a63ee888d06f1059e10f8a8482cb0d548d7416384362f4a0a9c70b0ada15da0a7c15302fe053c0be8ed082c33f5c0bd8e7e82a7382c4d1825b04aa3d0a0a7c17f202905362f8934b1e79051e16882ce8287177c009414193563a32099c6c51ec90446435920f0d650426433800f0d85035e2d1862b1406098c2e880d7083a48aa044c5950112087c30b88d6802b00542724107843e004a082c1fd028e052454940b991320e941d4827115be051460e406f8b86004a02ec60f0cb22abc91588951549016602e81d502b2402c2e0857880ab193c4584013820e01540098e7c80ab2cd402a813d119247940098b5d0d42347c5bb401380aa04f459a801316fe016459f89eb11921ea43d187ad108e1ebc43788eb17161e9c5a18b8901720d1c35f84c111c22c840378b82817327ac3cd8b6c80b3004c02c877d1715016659a8055027a004c5bf89eb0a36369202ac013020a1a9c02a8107021202e43368711171600dc02c8b828173042402a810701722e2c38886b706a6481409187008173042459a80b90632008a084cb6d00262dfc02a810716862ddc2a286e1166a0bfc0d4832b0d4223dc47986b5095a156c084814d10961ec40884109820a191490581090e122e2a084c01303fe2dfa02cc01316ee04145bf805916d9041e59a801316fe041c4f5405596ee004c5bf810502122e2c59f8b6d0ab604cc02a85a1166a1b8c35087090ffa0a2a099c23700262dfc27f8b6c8213015459f80b9002616843718b3522023afc4f18215018502e6009854280ab2cfc02a8b8b16da02e40848b43098a27aa084c10500ea2e0c5b68b350d4e23dc4798711021227ac0b587c703a62c841c08f3100962e22084cb83020a08dc59a868f0d72138c3a38109054a0e6c1c080288173085459a8f390f4620245b6801316fe2ddc4c389ea80ab041459a80b91706015403a41218d3a0482098c561107104be44285a8825b045c4b7412b808e318a094c9851151049632381408243191c090412383ca3c7a08dc05f0465044635a816480272ddc385823702222e2c357801316c6151c28891f710ca2db43ff8db310a22e0c9ec8b5c8027033c0888b8b0d5e1a6c11b8b770e162db428291f710ce482c3228d1f16ba195c329801282232ddc08887c516c6151c4f58b6d1d8e2cd2088c0cf063d04165b1811b1669033e0f289eb166a2a845bb854b019e041409e82b9022244e208dc9eb0236151c5bb411b85fe1fbc5b641119206191435291768213191401b8dbd1715041e550810b16d9033e0678b8a820b2a8459a8b6d05fe232c0a287a30f561ebc3bf880523ea226c1a38b630f121a5c5bb854b035a062c0c6833f167d040e0f0808e82030c1c15740ff9112068207ec59b060903ee324948881db222c72640d78d7218ac56c85d0809708842cb864b060209ac92f872f1dde1ea43d1804b0f32211c3da888105221904321934901fa06ac21782c908ca06fc92240d38cc627aa066ce151a7e1eac33d88051f6d032e1d2864d0c46087c6ef80888193) (q (ReplayFast.packedGroup 6 0x8424d8007073a004c00f832306e21e7a00fc01f0e220094057800d11124a3c02880270042001c1ce802902d638ca006c22524720084003800c804f00fc0038711004a02bc010924f0022126c1e08026807f48e40038711004a02bc0c6924f004200360098371001900961128711003e004c0088021000e0e7411b802525b2376a012c23709360c8c544823d07a64244012912a8053004c91c83711169001e010923906d6001c0ed8f96804f08dc01280d4800f001c02880070022009c02f9341000e009c388913309be21c42e58dbc804f12bc003802100221c4411b802710e21392013c0af07ca182a012c1730d7217e436a401589fe08da003c0250026007c91c87110d4623a435b8e591e7a48140e983690ac2001c2cc93092472009472c8369003e1c4435b81d3002623a479e85610d464814003859909ca013c00a4007812e17c40034025a4720dc40108025027612dc0138895245600a436d84e4804f008401287110d1e1b548db84b70972004401f92a3004e13943ba8758807f007c9a581d7002600a42cc921f09c900a600f81d70022004c3889309269616642ae80af140644c49154027845a4a8c2e484e4804b137c26e80110e221a8c35b80590da9008601081e50052009401388e70662137a012c1e52472008401480110026007c38886a327da427c8bb837103be009438f402983ca48e4010801f0022004c38886a300524fb484f917706d60dc401282450d1e1a4c34b86d525620cfc318849f01ea11cc02e402582061a7c0578ec92166127c07a824b004900a60f292390042040c00f869f00261c441b88dbd005202bc3ba93510aba00962cc8b172546009476640298042004491c81e50e22091434786d506d606b40358630804f004438883be8043079496c80110026007c38880210d7202bc36a83c10c22009c01483a70172141c4ac4029803e004c00880210e2202bc35c86d50c22009c0ae8237002600a400f40278782057450a823713aa009c01f84f91f06208c4f3403f9492032c52c4027855a285444c821f09e6032c524402180424d4485993ec804305740088013003e008420c846b004e00fc014c225005100fe60a8ec7198900a603e85071c2d009e2358419142a08dc5278a5b05fe0e8c27c84d2804348e40088013003e00847cd8237004e0f4c6888249047a1dcc73087ed06e208fa013cf9b0022004c11b823d02fe039c1254021a4720044009801f00424c246888249046e055c1e987ed06e20eda010c237044a0352008c2250022285400f92d90096004a008c6a30f8e00fc0088029003e4b640098021004e038c24b808f009208d4025cddb046d01263f08236804f021c8ca8021002200a43889239003e4b64009859106d60dc40f382250b320cd416d88e08043012400891c3004e4fb423d934b03ce4cb40104027a472007c03c8049007e0044014871125b2004c3518497216645b40b286b903aa0e4c36a82fd0c224c3c0138237046a0c343d588050096226452c87530301012e18687a9106a08dc4ff88ab0b7e2972024c1e5002100fe3c1801080531e0c11640118e8e00fc00880290026007c388839d0092012c02a805b1e9a10641d383d3047a415c0b9903080b7086c4e38f6704b6093c70b8ab31eb10156057805503e608d40858b7880ab06547a6404b86e248e2024d2390d4608b43298373241a1c4411680af07ca22140288b17251e004c351804b02360122025c25719f216b404f4049846e035467388a6807f004491c87110d4619b4068803f01760dc423488891d8900fe01480d1003e1a8c388866d002226143508013007e012402d834f144a0c0492f87a30f561ed440288b7009612a402a89f913f627f427b86b500ca22aa02aca2500aa2a12025ca5913ea2974452804a80b7004c01480d10e22007c00886a30cda4b6401f8049045a052469b850302d63ee2024c21b043e178c11a403f845a00fc1ce8f4c807f086c10f8b79171a24145e340118052057406886a30e2200fc00f817700260e7492787470022493c0248234807f508c8aa8b168053019c01486db007e06bc02d8bb6807f019c01486db02ee040c0458871007d012610d8ddb176500fe009801f24720dc43d991b3245646bc2cc402980ce040c045801309be139434b8cbf07721d1c1168029009236f411b823503121f848d991ae8053019c26f84b9034a13941dc87470e2244cc308839b003e32fc08180131b7a435c225822d046e00fc6ed8a25046a00a47a6900d1dea06ac4e940678e221a8c336806709be139416b844b0d11019e00f871127b2004c0338237007f141c27f8a79007e29f2033c13d24721a8c388866d03060c0c0fa801f25b24f6408180130ef608b411b80671bb608d2033d0d705fe1ad47dc8e550626019c0b5816f02da1ea43d18a25106a1ebc11d8a850f6a22dc404807700f61a84311839f024a0c442de871b14fa19fc1f8855f09dd03c610d821f17e5004691c81a900260dac1b881b70362414446f90411dea40347c580112071034638893d8803f007c00940998a9244e2024d239004e3e2c47c401f803e1c4435c86d50c22310402490111ac9012600f87110d721b543158d5e8083087c30b8716804f0dc402040258b8e18c200fccd51ac608f42ae801f0aae483c0c9401f9ac608f4012855d19aa007c0bf924f1f36) (ReplayFast.packedGroup 6 0x48ac0168575006e1c0444f836b1f5a17e41128803226216ca01bc0070b021b14333856e8057001c2c0804711c23df48de86c5005600dc4a3402b8d6e001c351870d005a006c015888f1be6060c185804305ba4e342f8822512b5011e003858114061b1435b944106d600dc01f80e90a1a1c3416e86c50d6e001c351852b008e196490540478d2607ac29587e3036a071a01fc0f711ba122a01bc0070b0246da01ac5310936090c17390fa804b0dac2be400f806e097c023802503ca245c01b881d007e31f400780c3042a469c75f8218804b00fc63e802512f620741204025806e030c01f8b172662085401a8433004900d601b80c3007e003c58b9331006a1a9435e832509122df403c82df0b8e0cdc060822b09ae245c0684079806e030c01f8b17006a1a9433c84bb0665009640e800f00f200943634079930a13c44588930807f00d4942865e806b00dc02380c3007e1aec35486910d7a07940f380790c8a171c2e5800f122e1b0443280350d761a3c91d83e500f6138c19288bd046d01ee0ae80ab0fd20e9c7cc4035801e1a6c01a803303aa09ec5fc8c7d014a212a03cc03f03be05e401b80470186079421b81e70d761a3435e8b172476221419281a1000a1af419286190c6a02548108fe31e363a4c0ac8f7502f606ac4e28012808f130401b402590ca1e9435e8024807f245c354803f2236011c82c403f922e003c3468037130a00fc04d813d042a183426086f4808f00dc260881c807f1a3c01b870d130a14b406784e2806f00fc48b800f006e1b1c43188091b022a146bb89871abd008e1b88022807f079435e870d00123ff401f8103008e0d4c03d8691238a02043bd829f00f214a4079847106c206841e383ee8103011c01f807b0d2247141848f2301fd01ee38688b9045d011e01b81030e1a01ec3bd84fb020601ec386877b006e00fc35e8613160e011c0408d3c80f700dc386810300f600fc35786bd0c2624fc3394103806e00245f9804705fe357c802801281ab0e2c46640b1844a181201fc1050162280c06a83530c4a24e42b6803e81ab041401b800f21ae1abc48b86c110ca1e9406a8102820b1c3401b807b0209041e2238a0306a6189489281e7145d01ee03d868a820b00dc851800f020a51ec332410580d602c2073cacf05de039a058c009006e0c6c5a48047001e1b1c43287a5006e428c35e88c9234e02c432282de81ab232408280d51449041686b8b070d3605142cf8a7082071a6c6238abf0b3e2ffa073c56d162103564658acc804b009402340d18d7a24ea067c5cb2415032e31586b90a6900060008b0d15222c640858b1a81730fec11b40af8ca6301201fc1a11f2600fa053c56b03ed027e9ec8630811b1b4c2d9407da306258c1404075846e313404f8a7505fe01d40468007019e13d4293807d1a9a34c40b581491e5e061a046ca75189a2fa42938d4d1d8e34c203aca75013e3134350808d1aee1c2435b82371ade14640538ca705c20d8c69887a511923ce46a681d3027a08540b58ecb00ea2f8c685849b057e36ec5f040a79ade29d40468d770e121adc11b8b7700fa35340e9816b0982089424d82bf1c61027e04f8d31011a35dc05385270115029e3848d6f0a9e4f64685409f811a35dc38493d90e6102366268237011a34c41d48a750a26041c1e5408f8a4e001a046c08b14ea35342938d6f046e393c0b58293011a023c24d82bf0da63f7a047c08b1a9a29d40b58e4f0a4e35bc046849b057e4002046cc4d05fe1c243bd8be3110e35e2045d239000e0c7a043ccf7151d01ee3bd84a680f31a4466d887d0d760d4c386866b0e0a07640534077850e0a3481a406787da08da032c2a5046d010e38892d90f7208940b4804306da454a021c4990025009617f802480471c3435d81690d6e4b6403b870d00ca1aec0f281690d6e008c6ca8067151e010c0b58b37154606143b6823680471c3403293d906f21aec0ef81e5022a05a4011878d00a200fc76c81150d760bd4963920d05a2108c1f48705122e46542c0890a80cb019435d870d02d21aec35b92d904be01de309862f22a50196386806506f2156438282d10c35019638686bb02d2019435486b700ee01e4002823d002501e635b86bb1b2a01ec03c8b7b03fe2dca03dcc5503fe312203cc6bb0d6e36546c181ff0a0221cc5ef407782d201ec03b8d9516d62f5461f821b04063afa03bc6e1000a019c34d8037031e08f45b38b191ada15145af81090c7a02345a9406780862dba032c70d0d7601dc01b807900ce01946ad40678d76358c32a870d0d6e1aec31a806680f735240218b6480f301dc01b870d00f2097c35d80651ae501e603b80370e1a1aec0ff825f00ca35fa03bc70d0d6e1aec6ca825f00c9019e00286bb0d1a173403b8361010a1bdc0334077a32645cc033d1070bba43ba032c6b70d76184c3178065220e0d848c940658d6e1aec309862f220e1bdc042405da4223f1c7bc405ba24a067201fc1a30342007401f40598ca61a946dc40558caa25ca027cf631fa205ec73a404b81760d5c4de4049847a360a01fc9451fce0d02014d2910565009e7fb8230804b0c34095402187022fca00fc97918b204fc8be4011846a22644e3821d020900360e78222800f003430f80250e221ae436a800d0bf20044010849b015e001c1e0854c801b48e400680510022)))) (q (q (ReplayFast.packedGroup 6 0x5ec81093a11fc505ce297853f0dad03062a28549018105c61fa823682df0fc411b416d87fa08da0b4c3f9046d058e30e823682c3188c11b4159881a08da0abc411046d054e2838236829f0f4c11b414b8d424c62099c00d02650526006877c828f1b84413414588aa08da09dc58b0b25024e059854b00e901de04980771e020a14785407780ee0a22093c2370772049c19288bc82730e9411b4089814a091a013c089004d024e81a8ef3050e40fa048c09104d6024a097c6b512a9003e0078d90806b003c01a412d801e2a3a094c00f1b29049600789128247003c5d84121801e04a208dc00f0925046600789c88223003c504410f801e2632086c00f02710416007917c8207003c4ba40f3801e35a2076c00f1961039e0078cfe81af003c68140cb801e3482060c00f1a2902ce0078b0a8163003c6cb40ab801e3622053c00f190d024e0078b408123003c591408b801e316203ec00f04224f646c8401f801e007a035c00f17f5015632983b50121013e058823680873b1432b8087056209d41818025137a030408c804a804b0ecc012403fa2463cf201bc05f267d00a601482b30126222454d40258776094a011c6570155006e2f685f70101004687290df0a724062006c08b0b02022c7278f3d0d6e20a401f82370a4e006c3878043261200343aa848307824e140128535063e0b1438a802301da08d4008804f01e612fa012c03f0086022c293800d07821b6435b882900d60092006c00d0f060002006c70f0116149c35b8055001a010c984801b0a6a0c7c179803680ab022c29380d70195010e0458f3d007e08dc02186d30e2a08942d940438d6e20a47d6836b0a6900fe2c5808a80632fcc5cd8a131749006e045801b00a2162c01885e5088e4cb402a801b00621794223803e8063006c38780950d6e149c08282370eea010c1e0805f078e195c4be402f8cae03a200dc031022a00c40a3801b000e0be200dc031003615ac03e401b846e149c0a380a7003600bc72491af01660f0c24f8042816703c417c40a7828e1adc07b80e724f101f635b9367105100c635b819b01660aac08180a7109a20a479e89bf046e149c086847308fa01f410492050676011401881b90782487c021410d81661adc1558103014e20bc41440a78ada029a081c08b01660824112823701660aac03a86b70b1616040f188291e7a401c94981031f5a1c5429985530a7243d474583f721d1040e3698f8b0285035632b895c81671c3c02e819b011602cc35b815300024cda059d2e10a4e1c3c3ba80b30d7e0f042c582370d6e1c3c0a980d5088e251c07b88e114060d6418f81030b65035611b86310aa21e02019c03301a9042e019822a801b00cc006407d806601f2084c0330d29002e019800a820b00cc33c41038066069a07fc033122103ee019891e81e700cc42440f180661f1a077c0330cd9036601980d881d300cc98340d180663ea2067c033225903260198e72818700cc2bc40c1806636e205fc0330b1d02ae0199176814b00cc106409b8066245204ac03326650236019938a811300cc103408780661bc2040c0330d3101ee87882591d1101e61128e2680eb01d40078d7c80db0d24163405da2aa00ce01986a50d4611d202dc403046d013609580f10025011e1fb8236807f0d0c8d740338d460c92018ce9b03e100ae18f86dc80471b4c38a89a6802f005c343802b0046195c98340238d6e1aec0078949006204ac6ca8023242200ca015c6b70256003c35b8c59072e1aec6ca8031004648444a4802b135e1aa46cb8d911ad235f469083ab05fe105c88f805d024221640c885db082500ce6c88d6913262fea018c6b70d7636549088d970b361adc00b812b0d7636544a4898f0f46065c5fd910b171500ae35b801d801e351200bc01d001f003c00b40238b2a166c6c7401d8d6e04ac35b8d4500461adc35d8d95003a26144d786a90d22004c6b482ff095200ac6cb86df0b36206442c87fb0d0a21143d888050f5a216c266910b068e36845fd833d027e099c6be80fb1a4100ae35b8d69010e321a011c0230d6e3642011c6b717161adc35d8d95129201b43728088803b1adc077400d9436091a004c353224a1c3400481e503ce007490287011172003200ec00903ca000400789e918b20d4c0f38a8f1e461c34347869119b6471419881a1003a00cc05f842500462634026802b00b63b6423883c91366309c6818ec719fd00ae007921113d210d406484fd0ce9008e0d0803106623b5426f92f70e3e1c1432a8d04801300041a9870d0012008c902400980020d4c386800902461c04011c0230ad100261a98f230e1a0e12000c6b70002481400385810d8a3082000c225007e3eb4015812d00024d440048013008e172405e40478d6e1574451867d0b8500fe003802b0b021b141544009805600040039351025a0024112803f008702343c0403f8d6e001c351913107823f8426a8364806f1724037402b9cb20dac7d680010c6200ac2e28dbc80573cf400088a30d6e39641b58007044a00ac588847d0bd602f2015cf3d137e0004071866a80031b1435b80070d461c34501802b1e7a3964333944106d6201c01f8fad05ba079c08781e1022e17cc2f88009006e16cc89883c1081616ec7f087210a2a13540ba89110b86000201bc013064600b665190b88057280c35b870d0056) (ReplayFast.packedGroup 6 0x4ac0078013073202c200fc0230c2604ac00780330026029c4b480b0803b010c00f4017825603cc00e8017130a3b1c096401780ea055c00b401980121c2c04381070ca6008a00bc017021e0c940ae4017825a0024385805d00fa007467b80a6801303cc004812d0a06022c09586a1028e01d2004c0f3019601d42a4812b0d420024371808b234a005c035812b00122474009401781561c2c00c80b10eea003c2cb80ed00ea12b4004812b06021a8400b812c803302ac03a812b001205640f285ab0165005e371812e8013005c05380cb001201040458047003202c403a80130256152436f86a11056086c43b91e5061a4564410868305fa3e9a023c04105e601ac095801301661a8410d8295009603146e040418012044200bc0a70162010400b812b01261b7c04591388083005c086401b8036001c35c91950bd620da00dc01b000100fe0d8804100e9006e00386d3044a006c05e91c3089e0394419814c8037006c3158225000e1b4c047871109b600fc0f591b325ee07240e5816500ea011c02080690ef6246a01fc05b269a0e1c01f405b800e136c315808f0da60894388920b00b606e49d0864507361844000874701de08b4034806f02e63932037c0130e9e00c2034c22d01ba08d4824405b8896000200dc225000e1b4c06d80e101c6006c26d80bd004a059200dc0070da6023c388801b01c6037c07080db004a0f6a00dc0070da61ae432f862b044a001c36986b900b6135400d8e8d0026033c0028ca304a242e482482ef0459006e04780070da618ac112805b09aa037c038888903c201a409b92cd003601ba038c0e300b6037c07080db00d200940cf406980ea038c99680df0ade011e0238389084d016e07180bd072246ba008c01100b61eda031c1672091011e3db804721de406c29c90e880ab01540b681711d1901560ba8e92809f4384746816f21d5012e05482f3022236b414a40438dda005c03e4035a41a0152019c01701d500960ed8c36803f005c07480ea803301ac00bc01906a60d6400b865701760174379801f06760ce446080330c064df401a401f802e02ec0dc802f0cae00641ad835906a6009400f8e970086055407b820500e1007e0128017017606e409e80190cae00bc1ad8359003e003c05886470dbe048407b81171c7e00d62138450804b005c00c8353005e24a200bc01906a6005c1938034802f006400b8359003e003c05886470dbe04ac2b580750da2319c081813d0131005e00b801f004a00641ad8353025a0c9c0bc804b009e01a42c580630cd101a600786130c5a3f8c873813902d6035a031c09d014601a4081404f89ba1a3c34b8beb1099012e193804b0056013c51491810275012e9848a290cd2483c43040178256007c012870b01d201d400c835b06b20d4c00780b10c8e21e400b884d0dfe13d432d811b025a0c9c0f186d10276251c23e8129009603f4422880100c60e6c18b801c80c701a405b857b0542082a025c0e70a8e0332012c01f001e02c42cb8647025601d407980c10dbe12b435a806280330064386805d001100660808025053603a41338273052e0064058812b003e003c0988074803303a4892801f001e02c40218017130a006412e87068033045400c4025820202140178273224a00948db8018804b1214017805d0cae09d41399125022e02d40cc8ae100961c1c0128016816b0cfc348870719ce270a042c101016204ac00f80b500ea099c00780850e0a1c2c0984085801e099c0988cb30e1604a4126870123024d441938084826303042cb86470dbe1a7442b89a5082e04c205ac10104ce007c00780b10b2e191c36f812b0cb6190442280b5031601d4098813f0d0104c641880d6816b02d400f800f0162191c2cb810104ce196c320884523ca04ac19f82fd010e0a8471d40b5803e003c05886470b2e0404133865b0d3a1c2c03a80c10169040600f800f0162165c0958341067a062c03a8691026223040a586ed0201052e36f87030e02156432d854101ae12b435a814b025a054c40791dc82630cf4348834100ea062c00f800f0162165c0bb86ed0cae1c0c38085590cb604c20bbc0e9067a1a441a0819924ee03d4168856f0e0d055e2a3801c827f12b407941318a82032a08dc479084504660ad8012808304c487a401f80ea02c408c813f0caa03a4060812b003e03a40204119827e032a020c4170dbe12940ab40238082008c3098129001e056408c81768083003c08d801302520564020812a82ef165403582f70255058e192816282bb0574297828f1ee505660f28159032905ce023904682d3056c7264163809a18dc1168dd9209905660f2808f0219048e2cb812313c104c687e85392039019635c89a11bd6168c26c81310dda44cc040402b80ca0564308802b0d720f840b180f508e6026c304416380ca184401586b920ba4bd203bcded02da01da0acc0650c221c24899406582b21844192806482b319bc6ec41578156326c07940658b16055a015c02b0cde0192015c61102b2023c01541598252058c0094157a3f6013c0ab8e8f02da0f848764157a3f6013c0ab816907c23a22027c04f23f63a4c2c5910301720f84878404fa1fe4c247498159008e440c878920f02e615fc9a6804e82e708947498173238643c42c58175808e43fa0b9d10721f216340b986dd09b604b403a8f750a72)) (q (ReplayFast.packedGroup 6 0x1e0128017044a0052002c009000e126c001803b005a0012003c00b001208940118007005a00bc0068019006a004c2e185c9003a313c05e401d806e007c00e8ce71b6a009a01dc03b002608f468d403b814201240094039845a08d401c903c8037168c00d8ac68043126c191800280170024005400f8e9e0082006c6530c610006000800e8013003400440398002034a01bc149001100ce00085a6806300042da402f8d7e0022016c55d001100ae16e8008804f00041ec4025a472002200fc7090011007635b8008803718ac004401980020bca00bc6cf0011000e00190fb0036005c00c85571d19006600b800321f601fc90790e0802f002400190fb0032464418e8013002e0894746807f0172438487583870bf200140a0805f0d7e0f1200dd0eb0172019c746930921c1000e00e801b0032000a00ec52b00370004004801d003e006c09980bc80370024000801d003e43ac29384bd00363dc427a801900461b3c9848e8d007a24a40f68db70352009c0a78a7b1462009480e811f02a21d5c3b7802b1fbe06f4a10840900d900ae000821303d9009e00081ed035236dc4948f71007a12f400c8a65004a407408f81510eae1d7c41f82131fbd00960d484bd1b9e374400c93a10366320c7ef8f1701f2021c08e864502a212343ad854f0e8602b2011cfad001100760048fad0012000400e84d50d72149c31593090026009c746904904b616d485c401d8012149c00c8a150e123eb416e8013003a02f40288062803b002438486b90e2a053437f870107be4c8200dc0091f5a0024000801d0d9e006c870924f0026008c616802507ce03d4071834505f200b2012c009003218ac00b805d0f15008e0048013003a493c36484d7003e18ac2fc80d1099d007e2f28008803b43ac00e801b249e02f200dc15f0036120a00ed24f00a9006e00486c90b82030a00cc22502323a3200bc00101a63142001c00900021c3c00b90b905e6017400140178002004c06982251d1a328c00c826104b603d487f9049005e005a00cce8d1946098412d90ff209200bc3f692d70179000e004870f0eea0f040014017925a1fb4027401582b6005c749401180020c7a005c00103d9001e2be800880071e2c870400180120004003800d0a55000600480030e221dec00080088007002400a8003000e004436986cd09aa023c3888a030016006c00c86090cce00741b492ad0ade1c0a00ed30902850066004800700221b340018097265900560048003000e135400886cd002a006c388808926121b4c00c81428037017c085401986e2004200ac009000e000c26a80110d9a1c4404493090da603c412f80370026177c1b482ed087d004600480190012001c00193090022006c36484d500261b9c06486310b9202342e140118012000c3dc8055241e0052001c009000e004400e937f0da6000c047871100760de200ec009000e004400d86d30006023c2f284c3017900461128003003a031c0088164803b002400cc003011e130a008c009011e46cc001c009000e006411286cd0022000c047871106d607840d683950e0600042f2918700ae287200cc0091f5a0046004808f0e22006c008809f093500460048007044a1b4c00d8003017a4d441f28075072202f48e181b1002200fa001c0091b7a002400384db09aa023c3888019003a1b3400f80030caa168c9ec8ad900ca2e3c0758081014a036418540038012007c0158007003a089436680190c8a136c49384d50736023c3888027004603bc02e844b00c203ec0dc8025026e020400985df0bfa000c03b81612339000e0018030804b20cc0398583014a181a011c009000e3f8426a801d0d9a009c00f802b044a006432c8023004a03d404d8142804b002400384d5003a1b34013801f0056006426d8927265a136405f80b7055609cc0124023a262042405b82ab01fe207c427401f8012023c0c48009000e007436684d5003203240158023003e00e42e5803280730024011801f000e007436684d500320324015802700672434009402b86e20072011c36b0039007e0048007003a1b3426a8019241e089496c80c9003e25ac0b88e631d320c54718401f9c5a25dc7304015802a3a2200ec00900321ee4907808f044a00740c4801580aa0054878401d9d263a2401580548033002400d86e6802f00243088fac802b04d4875400f800a01ec24c8c4b00a9002600c8009002a02aa004c00f002e25b40044015801e005c00a80090e160ee47418083065e025472b8059015d00662b8800f002a005c004896d1d060cbc0194015803e01d40828009002a007400780170772194c00c8039004618442ea89a900a601142134039802e003c1dc865300321ddc088803502260bcc0a2803908a611b42134023801e194c22686350045005600a80a70126003c00b800902562a7410a925f0f4603cc09687af0f7d0056004812b014e1b84180800f002e47e41b388b0801f03cc0b180b100120174385800f0d3a191c03a80ab002a051a00fc0ed0033005c00f800901e202c408286df0982003c02082110032252c31280930246239c33b4041803e1aec386800901e21aac058822d009a376431b903b012202c400480f1009a003c6ec801f0d761c34355822d0c6e40ec0928969014d00ce2988e568047049c00b401f803e005c004870d0c79007e00f80930c26) (q (ReplayFast.packedGroup 2 0x561168039166205a2007c657017600a2000c0130012000424d80210006056c0508d0102d601e2000c00b004a002400280130a56006c00780d50cae02ec905801505f6005c0004015800a004c004800b004a14ac00d800f0cae3e2c00682b104021e42007c019045a00e4007815b044a3932006c0090065) (ReplayFast.packedGroup 1 0x1125b2004c0048001000a0894001802b000e29fa001c0090062003400180090002002c00a800f0646056c713816b1aad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34420 : (runProg 6 (evenMask 217) (s34420,get4 s34420 0) p34420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7285,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4782 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,(R (R Z5336 u90 90) u117 117),Z1830,Z1830⟩,⟨Z2658,Z6729,Z2658,Z2658⟩⟩,⟨⟨Z163,Z3879,Z7598,Z163⟩,⟨(R Z1075 u117 117),(R Z4887 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,(R Z5573 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z6836,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4206 u100 100),(R Z7763 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2248,Z2248⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6975,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z561,(R Z4576 u117 117),Z561,Z561⟩,⟨(R u1 Z1668 1),(R (R Z5179 u84 84) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2487 80),(R (R Z5840 u56 56) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7360 u28 28),(R u65 Z23 65)⟩,⟨Z882,(R Z4819 u76 76),Z882,Z882⟩,⟨(R Z1920 u117 117),(R Z5366 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2681,Z6751,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4006 u76 76),Z7641,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1112,Z1112⟩,⟨(R Z2080 u120 120),(R Z5623 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6857,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4274 u90 90),Z7813,(R u1 Z396 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2265,(R (R Z5750 u56 56) u120 120),Z2265,Z2265⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1717,Z5229,Z1717,Z1717⟩,⟨(R u57 Z2524 57),Z6002,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7518,(R u1 Z39 1)⟩,⟨Z940,(R (R Z4843 u76 76) u100 100),Z940,Z940⟩,⟨Z1957,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1957,Z1957⟩,⟨Z2741,Z6771,Z2741,Z2741⟩⟩,⟨⟨Z296,(R Z4052 u84 84),Z7698,Z296⟩,⟨(R u7 Z1143 7),(R Z4947 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2143,(R Z5665 u100 100),Z2143,Z2143⟩,⟨(R Z3092 u64 64),Z6879,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z446,Z4442,Z7843,Z446⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5113 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2319,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2319,Z2319⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4716 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),(R (R Z5265 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2589,Z6359,Z2589,Z2589⟩,⟨Z3614,Z7220,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z7561,Z87⟩,⟨Z989,(R Z4866 u76 76),Z989,Z989⟩,⟨(R u7 Z1990 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6811,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u84 84) u100 100),(R Z7743 u28 28),(R u71 Z321 71)⟩,⟨Z1193,(R Z5004 u109 109),Z1193,Z1193⟩,⟨Z2186,(R Z5688 u100 100),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6899,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4506 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5153 u84 84) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2408,(R (R Z5807 u107 107) u117 117),Z2408,Z2408⟩,⟨Z3424,Z7114,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4755 u76 76) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5288 u109 109) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2630,Z6673,Z2630,Z2630⟩,⟨Z3656,(R Z7253 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R Z7310 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R Z4789 u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5350 u90 90),Z1834,Z1834⟩,⟨Z2662,Z6736,Z2662,Z2662⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3931,Z7612,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1082,Z1082⟩,⟨Z2043,(R (R Z5589 u100 100) u107 107),Z2043,Z2043⟩,⟨(R u121 Z2952 121),(R Z6841 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4218 u107 107),(R Z7768 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1280 121),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,(R (R Z5728 u109 109) u117 117),Z2252,Z2252⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6982 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4584,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,(R (R Z5850 u56 56) u120 120),Z2497,Z2497⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7490,(R u65 Z27 65)⟩,⟨Z909,(R (R Z4826 u76 76) u100 100),Z909,Z909⟩,⟨Z1924,(R (R Z5373 u90 90) u107 107),Z1924,Z1924⟩,⟨(R Z2691 u56 56),Z6755,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z267,(R Z4012 u76 76),(R Z7650 u28 28),Z267⟩,⟨Z1121,Z4927,Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R (R Z5635 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4284 u90 90) u109 109),Z7821,(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5759 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3327,Z7027,Z3327,Z3327⟩⟩,⟨⟨Z652,(R Z4660 u117 117),Z652,Z652⟩,⟨Z1726,(R (R Z5244 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7185,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R Z7526 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4849 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1966,(R (R Z5392 u90 90) u109 109),Z1966,Z1966⟩,⟨(R u62 Z2780 62),Z6794,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4068,Z7713,(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),Z4968,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2154,(R Z5670 u100 100),Z2154,Z2154⟩,⟨Z3105,Z6887,Z3105,Z3105⟩⟩,⟨⟨Z456,(R (R Z4482 u100 100) u109 109),Z456,Z456⟩,⟨(R u27 Z1554 27),(R (R Z5132 u84 84) u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2356 62),(R (R Z5791 u107 107) u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4735 u76 76) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1763,(R Z5273 u117 117),Z1763,Z1763⟩,⟨Z2602,Z6422,Z2602,Z2602⟩,⟨Z3619,Z7227,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,Z7583,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1030,Z1030⟩,⟨(R u7 Z1996 7),(R (R Z5524 u100 100) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),Z6818,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4154 u84 84) u107 107),(R Z7748 u28 28),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R (R Z5009 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2196,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2196,Z2196⟩,⟨(R u62 Z3191 62),Z6906,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z500,(R Z4520 u107 107),Z500,Z500⟩,⟨Z1637,(R (R Z5159 u84 84) u107 107),Z1637,Z1637⟩,⟨(R Z2427 u63 63),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1817 u107 107),Z5293,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6713,Z2640,Z2640⟩,⟨Z3666,Z7261,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7325,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4793 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1838,Z1838⟩,⟨Z2666,Z6740,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z3978 u76 76) u84 84),Z7623,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1098 u30 30),(R Z4904 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5599 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4230,Z7798,(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R Z5060 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2256,(R Z5734 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3303 126),Z6990,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,(R Z4596 u107 107),Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z5198 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u110 110),(R (R Z5860 u56 56) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,Z7497,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4833 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R Z5377 u90 90),Z1937,Z1937⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6759,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z272,(R (R Z4020 u76 76) u109 109),Z7671,Z272⟩,⟨(R Z1127 u94 94),(R (R Z4934 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2100 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),Z6866,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4308 u90 90),Z7826,(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z5765 u56 56) u109 109) u120 120),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3339,Z7039,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z679 80),Z4668,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1738,(R (R Z5254 u100 100) u117 117),Z1738,Z1738⟩,⟨Z2563,Z6142,Z2563,Z2563⟩,⟨Z3574,Z7204,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7535,(R u65 Z64 65)⟩,⟨Z973,(R (R (R Z4856 u56 56) u76 76) u120 120),Z973,Z973⟩,⟨(R Z1974 u110 110),(R Z5397 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 Z2792 62),Z6799,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4086 u107 107),Z7723,(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R (R Z4988 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,(R (R Z5675 u100 100) u107 107),Z2161,Z2161⟩,⟨Z3115,(R Z6891 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z462,(R Z4490 u100 100),Z462,Z462⟩,⟨(R Z1577 u63 63),(R Z5138 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2364 62),(R Z5796 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4742 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5278 u107 107),Z1771,Z1771⟩,⟨Z2610,(R Z6551 u28 28),Z2610,Z2610⟩,⟨Z3635,(R Z7238 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z4877 u76 76) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5534 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),Z6825,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4176 u84 84) u117 117),(R Z7752 u28 28),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,(R (R Z5703 u100 100) u117 117),Z2212,Z2212⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z6922 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z515,(R Z4540 u117 117),Z515,Z515⟩,⟨(R u80 Z1649 80),(R (R Z5165 u84 84) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,(R Z5821 u109 109),Z2454,Z2454⟩,⟨Z3443,(R Z7132 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4771 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1822,(R Z5299 u117 117),Z1822,Z1822⟩,⟨Z2645,Z6719,Z2645,Z2645⟩,⟨Z3677,Z7268,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7354 u28 28),(R u65 Z19 65)⟩,⟨Z873,(R (R Z4814 u76 76) u100 100),Z873,Z873⟩,⟨Z1893,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1893,Z1893⟩,⟨Z2674,Z6745,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3986 u76 76) u90 90),Z7628,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z4911 u84 84),Z1105,Z1105⟩,⟨Z2071,(R (R Z5614 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u125 125),Z6851,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,Z7808,(R u71 Z370 71)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R Z5064 u84 84) u107 107),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2260,(R (R Z5740 u56 56) u120 120),Z2260,Z2260⟩,⟨Z3319,(R Z6997 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z628,(R Z4614 u107 107),Z628,Z628⟩,⟨Z1706,(R (R Z5204 u90 90) u117 117),Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z5958,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,Z7168,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7508,Z35⟩,⟨(R u27 Z919 27),(R (R Z4839 u76 76) u100 100),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1951,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1951,Z1951⟩,⟨Z2722,Z6763,Z2722,Z2722⟩⟩,⟨⟨Z291,(R Z4032 u76 76),(R Z7692 u28 28),Z291⟩,⟨(R u7 Z1135 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5656 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z6874,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4396,Z7830,(R u65 Z431 65)⟩,⟨Z1485,(R (R Z5103 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3355,Z7045,Z3355,Z3355⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4699 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,(R Z5260 u109 109),Z1755,Z1755⟩,⟨Z2584,Z6206,Z2584,Z2584⟩,⟨Z3593,Z7211,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7550,(R u65 Z68 65)⟩,⟨Z980,(R Z4862 u76 76),Z980,Z980⟩,⟨(R u7 Z1981 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6806,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4108 u117 117),(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z4994 u100 100) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R (R Z5680 u100 100) u109 109),Z2171,Z2171⟩,⟨Z3120,Z6895,Z3120,Z3120⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4502 u56 56) u100 100) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u127 Z1594 127),(R Z5142 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2401,(R Z5800 u107 107),Z2401,Z2401⟩,⟨Z3413,Z7103,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1789,Z1789⟩,⟨Z2619,Z6614,Z2619,Z2619⟩,⟨Z3645,(R Z7249 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7593 u28 28),Z159⟩,⟨Z1070,(R Z4883 u76 76),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R (R Z5548 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z6832,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7757 u28 28),Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5023 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2244,Z5712,Z2244,Z2244⟩,⟨(R u127 Z3255 127),(R Z6961 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4556 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1654 u94 94),(R Z5172 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3449,Z7138,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),(R Z4777 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,(R Z5308 u117 117),Z1826,Z1826⟩,⟨Z2649,Z6723,Z2649,Z2649⟩,⟨Z3696,Z7274,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7288,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4785 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1831,Z1831⟩,⟨Z2659,Z6731,Z2659,Z2659⟩⟩,⟨⟨Z164,Z3881,Z7605,Z164⟩,⟨Z1076,(R (R Z4890 u76 76) u117 117),Z1076,Z1076⟩,⟨Z2031,(R (R Z5574 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u57 Z2947 57),Z6837,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4208 u100 100),(R Z7764 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R (R Z5039 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2249,(R Z5723 u107 107),Z2249,Z2249⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6976,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4578 u56 56) u120 120),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R (R Z5844 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,Z7367,(R u65 Z24 65)⟩,⟨Z885,(R (R Z4822 u76 76) u117 117),Z885,Z885⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5369 u90 90) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2682,Z6752,Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4008 u76 76),(R Z7646 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z4919 u84 84),Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5625 u109 109),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6858,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4276 u90 90),Z7818,(R u1 Z398 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5071 u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2266,(R Z5754 u107 107),Z2266,Z2266⟩,⟨Z3324,Z7018,Z3324,Z3324⟩⟩,⟨⟨(R Z649 u109 109),Z4650,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1723,(R Z5231 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6010,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7178 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,Z7520,(R u1 Z40 1)⟩,⟨Z956,(R (R (R Z4845 u76 76) u100 100) u117 117),Z956,Z956⟩,⟨Z1960,(R (R Z5388 u90 90) u107 107),Z1960,Z1960⟩,⟨Z2744,Z6774,Z2744,Z2744⟩⟩,⟨⟨Z297,Z4056,Z7705,Z297⟩,⟨(R u7 Z1145 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2147,(R Z5666 u100 100),Z2147,Z2147⟩,⟨(R (R Z3093 u28 28) u64 64),Z6881,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R Z4474 u100 100),Z7844,Z450⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2320,(R Z5784 u117 117),Z2320,Z2320⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4722 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5266,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2592,(R Z6409 u28 28),Z2592,Z2592⟩,⟨Z3615,Z7222,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R Z7568 u28 28),Z88⟩,⟨(R Z992 u28 28),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6813,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4144 u84 84) u100 100),(R Z7744 u28 28),(R u71 Z322 71)⟩,⟨Z1203,Z5006,Z1203,Z1203⟩,⟨(R Z2187 u110 110),(R (R Z5689 u100 100) u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6900,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4507 u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2412,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2412,Z2412⟩,⟨Z3425,(R Z7118 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2632,Z6674,Z2632,Z2632⟩,⟨Z3661,(R Z7255 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,Z7313,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R (R Z5352 u90 90) u100 100),Z1835,Z1835⟩,⟨Z2663,Z6737,Z2663,Z2663⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z3939 u107 107),Z7613,(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z1086,Z1086⟩,⟨Z2045,(R Z5591 u100 100),Z2045,Z2045⟩,⟨(R u121 Z2953 121),(R Z6842 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4220 u107 107),Z7777,(R u71 Z363 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5054 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2253,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2253,Z2253⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6985,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z599,(R (R Z4590 u107 107) u109 109),Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2498 80),(R (R Z5854 u56 56) u120 120),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7491 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4827 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R (R Z5374 u90 90) u109 109),Z1925,Z1925⟩,⟨Z2694,Z6756,Z2694,Z2694⟩⟩,⟨⟨Z268,(R (R Z4014 u76 76) u107 107),Z7660,Z268⟩,⟨(R Z1123 u94 94),(R Z4929 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z5636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4294 u90 90),Z7823,(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5078 u84 84) u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5761 u109 109),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3328,Z7031,Z3328,Z3328⟩⟩,⟨⟨Z657,(R (R Z4662 u56 56) u120 120),Z657,Z657⟩,⟨Z1729,(R (R Z5249 u100 100) u107 107),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6031,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7186,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z7527 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4850 u76 76) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1969,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1969,Z1969⟩,⟨(R u62 Z2781 62),Z6795,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4076 u100 100),Z7714,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z4971 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,(R (R (R Z5672 u100 100) u107 107) u109 109),Z2157,Z2157⟩,⟨Z3106,Z6888,Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4485 u100 100),Z459,Z459⟩,⟨(R u27 Z1559 27),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u62 Z2358 62),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z7090,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4739 u76 76) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1764 u100 100),(R (R Z5274 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2605,(R Z6538 u28 28),Z2605,Z2605⟩,⟨Z3620,(R Z7228 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5525 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6819 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R Z7749 u28 28),(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),Z5010,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2198,(R Z5696 u100 100),Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6910,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4524 u109 109),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u80 Z1638 80),(R (R Z5160 u84 84) u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 Z2435 127),(R Z5817 u109 109),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3433,(R Z7129 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1819,(R Z5294 u117 117),Z1819,Z1819⟩,⟨Z2642,Z6714,Z2642,Z2642⟩,⟨Z3668,Z7262,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,Z7328,(R u1 Z16 1)⟩,⟨Z859,(R (R Z4794 u76 76) u90 90),Z859,Z859⟩,⟨Z1844,(R (R Z5356 u90 90) u100 100),Z1844,Z1844⟩,⟨Z2668,Z6741,Z2668,Z2668⟩⟩,⟨⟨Z194,(R (R Z3980 u76 76) u84 84),Z7624,Z194⟩,⟨(R Z1101 u30 30),(R (R Z4905 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),(R Z5600 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6846 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4240 u117 117),Z7799,(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5061 u84 84) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2257,(R (R Z5735 u56 56) u120 120),Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z6993 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,(R Z4598 u107 107),Z621,Z621⟩,⟨(R u65 Z1701 65),(R (R Z5199 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z5864 u117 117),Z2507,Z2507⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7499,(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R (R Z4834 u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,(R (R Z5378 u90 90) u117 117),Z1945,Z1945⟩,⟨(R (R Z2716 u84 84) u100 100),Z6760,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨Z287,(R Z4022 u76 76),(R Z7689 u28 28),Z287⟩,⟨(R Z1128 u94 94),(R (R Z4940 u90 90) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),(R Z5653 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6867,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4376 u100 100),Z7827,(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R (R Z5082 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5766 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4682 u56 56) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1743,Z1743⟩,⟨Z2570,Z6149,Z2570,Z2570⟩,⟨Z3579,(R Z7205 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7539,(R u65 Z65 65)⟩,⟨Z974,(R Z4857 u76 76),Z974,Z974⟩,⟨(R Z1975 u110 110),(R (R Z5399 u90 90) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2815 126),Z6801,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4088 u107 107),Z7727,(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z4991 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2162,Z2162⟩,⟨Z3117,Z6892,Z3117,Z3117⟩⟩,⟨⟨Z464,(R Z4494 u100 100),Z464,Z464⟩,⟨(R u127 Z1583 127),(R (R Z5139 u84 84) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 Z2365 62),(R Z5797 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7099,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4745 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5279 u107 107),Z1773,Z1773⟩,⟨Z2611,(R Z6555 u28 28),Z2611,Z2611⟩,⟨Z3641,Z7241,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R (R Z5539 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6827,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7753 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5017 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2213,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2213,Z2213⟩,⟨(R u127 Z3244 127),Z6952,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4542 u56 56) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1650,(R (R Z5167 u84 84) u109 109),Z1650,Z1650⟩,⟨Z2459,(R Z5823 u109 109),Z2459,Z2459⟩,⟨Z3445,(R Z7133 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4772 u76 76) u100 100),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1823,(R (R Z5300 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2646,Z6720,Z2646,Z2646⟩,⟨Z3689,Z7270,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7355 u28 28),(R u65 Z20 65)⟩,⟨Z875,(R Z4815 u76 76),Z875,Z875⟩,⟨Z1894,(R (R Z5361 u90 90) u100 100),Z1894,Z1894⟩,⟨Z2675,Z6746,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3988 u76 76) u90 90),(R Z7633 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z4914 u84 84),Z1106,Z1106⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5618 u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6852,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4260 u90 90),Z7809,Z387⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5066 u84 84),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2261,(R (R Z5744 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3320,(R Z6999 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z631,(R Z4616 u107 107),Z631,Z631⟩,⟨Z1712,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z5962,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z7170,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,Z7510,(R u1 Z36 1)⟩,⟨(R u27 Z922 27),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1953,(R (R Z5383 u90 90) u107 107),Z1953,Z1953⟩,⟨Z2725,Z6766,Z2725,Z2725⟩⟩,⟨⟨Z293,(R (R Z4036 u76 76) u117 117),(R Z7693 u28 28),Z293⟩,⟨(R u7 Z1137 7),(R (R Z4944 u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R Z5660 u56 56) u100 100) u120 120),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6875,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z436,(R (R Z4412 u56 56) u120 120),Z7834,Z436⟩,⟨Z1487,(R Z5109 u84 84),Z1487,Z1487⟩,⟨Z2313,(R Z5775 u117 117),Z2313,Z2313⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R Z4700 u56 56) u120 120),Z705,Z705⟩,⟨Z1756,Z5261,Z1756,Z1756⟩,⟨Z2585,Z6215,Z2585,Z2585⟩,⟨Z3596,Z7213,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7557,(R u65 Z69 65)⟩,⟨Z982,(R Z4863 u76 76),Z982,Z982⟩,⟨(R u7 Z1984 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6807,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4112 u56 56) u120 120),(R Z7739 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z4995 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2177,Z2177⟩,⟨Z3121,Z6896,Z3121,Z3121⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u127 Z1595 127),(R (R Z5144 u84 84) u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2402,(R Z5802 u107 107),Z2402,Z2402⟩,⟨Z3415,Z7105,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z787 80),(R Z4749 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1790,(R Z5283 u107 107),Z1790,Z1790⟩,⟨Z2620,Z6634,Z2620,Z2620⟩,⟨Z3647,(R Z7250 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3876,(R Z7594 u28 28),Z160⟩,⟨(R Z1072 u117 117),(R Z4884 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5552 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6833,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4182 u84 84),(R Z7759 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5027 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2245,(R Z5713 u117 117),Z2245,Z2245⟩,⟨(R u127 Z3256 127),Z6964,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z548,(R Z4560 u109 109),Z548,Z548⟩,⟨Z1659,(R Z5173 u84 84),Z1659,Z1659⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z819 1),(R Z4778 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1827,(R (R Z5310 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2651,Z6724,Z2651,Z2651⟩,⟨Z3703,Z7275,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z7308,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,(R Z5338 u90 90),Z1832,Z1832⟩,⟨Z2660,Z6734,Z2660,Z2660⟩⟩,⟨⟨Z165,(R Z3895 u76 76),Z7607,Z165⟩,⟨Z1077,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1077,Z1077⟩,⟨Z2032,(R (R (R Z5581 u56 56) u117 117) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2948 57),(R Z6839 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4214,(R Z7765 u28 28),(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5043 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2250,(R Z5725 u109 109),Z2250,Z2250⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6978,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4581,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1678 1),(R Z5181 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2489 80),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3498,Z7149,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7379,(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z4823 u56 56) u76 76) u120 120),Z887,Z887⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2686,Z6753,Z2686,Z2686⟩⟩,⟨⟨Z247,(R Z4009 u76 76),(R Z7647 u28 28),Z247⟩,⟨Z1115,(R Z4921 u90 90),Z1115,Z1115⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5628 u109 109) u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4278 u90 90) u107 107),Z7819,(R u1 Z401 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5074 u84 84) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2268,(R Z5755 u107 107),Z2268,Z2268⟩,⟨Z3325,Z7019,Z3325,Z3325⟩⟩,⟨⟨(R Z650 u109 109),Z4654,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1724,(R (R Z5232 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6014,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7179,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R Z7523 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1962,(R (R Z5390 u90 90) u109 109),Z1962,Z1962⟩,⟨Z2772,Z6775,Z2772,Z2772⟩⟩,⟨⟨Z298,(R Z4058 u90 90),Z7707,Z298⟩,⟨(R u7 Z1146 7),(R Z4950 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2149,(R Z5667 u100 100),Z2149,Z2149⟩,⟨(R (R Z3094 u28 28) u64 64),Z6884,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4478 u100 100) u107 107),Z7849,Z452⟩,⟨(R Z1499 u125 125),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),(R (R Z5786 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4724 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),(R Z5268 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2598,(R Z6410 u28 28),Z2598,Z2598⟩,⟨Z3616,Z7223,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R Z7578 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z4869 u76 76) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5522 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u63 63),Z6814,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4146 u84 84),(R Z7745 u28 28),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),Z5007,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2188 u110 110),(R (R (R Z5690 u56 56) u100 100) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3181 62),Z6903,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u27 Z496 27),(R Z4508 u100 100),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2423,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2423,Z2423⟩,⟨Z3427,Z7123,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4758 u76 76) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5290 u109 109),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2633,Z6675,Z2633,Z2633⟩,⟨Z3663,(R Z7256 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,Z7316,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5353 u90 90) u100 100),Z1836,Z1836⟩,⟨Z2664,(R Z6738 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3974 u76 76),Z7614,(R (R Z190 u84 84) u100 100)⟩,⟨Z1088,(R (R Z4899 u76 76) u117 117),Z1088,Z1088⟩,⟨Z2048,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2955 121),(R Z6843 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4224 u109 109),Z7778,(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5057 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2254,(R Z5730 u109 109),Z2254,Z2254⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6987,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z609,(R (R Z4592 u107 107) u109 109),Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5194 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2499 80),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3506,Z7156,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7494,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4829 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,(R Z5375 u90 90),Z1928,Z1928⟩,⟨(R (R Z2713 u100 100) u120 120),Z6757,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z269,(R (R Z4016 u76 76) u107 107),Z7668,Z269⟩,⟨(R Z1124 u94 94),Z4930,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5640 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z6864,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4300 u90 90) u117 117),Z7824,(R u65 Z421 65)⟩,⟨Z1461,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1461,Z1461⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5762 u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3333,Z7032,Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4664 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1734,(R (R Z5250 u100 100) u109 109),Z1734,Z1734⟩,⟨(R Z2556 u117 117),Z6059,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z7202,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R Z7529 u28 28),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R Z4853 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1971 u110 110),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 Z2789 62),(R Z6796 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4082,Z7715,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4973,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,(R (R Z5673 u100 100) u107 107),Z2159,Z2159⟩,⟨Z3107,Z6889,Z3107,Z3107⟩⟩,⟨⟨Z460,(R Z4486 u100 100),Z460,Z460⟩,⟨(R u27 Z1564 27),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u62 Z2360 62),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7091,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4740 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1765,Z5275,Z1765,Z1765⟩,⟨Z2607,(R Z6542 u28 28),Z2607,Z2607⟩,⟨Z3632,Z7231,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,Z7586,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4874 u76 76) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z6821,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4164 u84 84),(R Z7750 u28 28),(R u71 Z328 71)⟩,⟨Z1210,(R Z5013 u109 109),Z1210,Z1210⟩,⟨Z2207,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2207,Z2207⟩,⟨(R u126 Z3201 126),Z6912,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u27 Z509 27),Z4526,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u80 Z1640 80),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 Z2437 127),(R (R Z5819 u109 109) u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3437,(R Z7130 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4766 u76 76) u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1820,(R (R Z5295 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2643,Z6717,Z2643,Z2643⟩,⟨Z3670,Z7265,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨Z864,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z864,Z864⟩,⟨Z1871,(R (R Z5358 u90 90) u100 100),Z1871,Z1871⟩,⟨Z2669,Z6743,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3982 u76 76),Z7625,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4909 u84 84) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),Z5601,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6847 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4244 u56 56) u120 120),Z7800,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u27 Z1358 27),(R Z5062 u84 84),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2258,Z5736,Z2258,Z2258⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z625,(R (R Z4608 u107 107) u117 117),Z625,Z625⟩,⟨(R u65 Z1703 65),(R (R Z5200 u90 90) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7165,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7505,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1948,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1948,Z1948⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6761,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z288,(R Z4026 u76 76),(R Z7690 u28 28),Z288⟩,⟨Z1129,(R Z4941 u90 90),Z1129,Z1129⟩,⟨Z2105,(R (R Z5654 u100 100) u107 107),Z2105,Z2105⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6869,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4380,Z7828,(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2300,(R Z5770 u117 117),Z2300,Z2300⟩,⟨Z3352,Z7041,Z3352,Z3352⟩⟩,⟨⟨Z683,(R (R Z4684 u56 56) u120 120),Z683,Z683⟩,⟨Z1744,(R Z5256 u100 100),Z1744,Z1744⟩,⟨Z2581,Z6151,Z2581,Z2581⟩,⟨Z3589,Z7208,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7547,(R u65 Z66 65)⟩,⟨Z976,(R (R Z4859 u76 76) u107 107),Z976,Z976⟩,⟨(R Z1976 u110 110),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2816 126),Z6802,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4092 u109 109),(R Z7734 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z4992 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2164,Z2164⟩,⟨Z3118,Z6893,Z3118,Z3118⟩⟩,⟨⟨Z473,(R (R Z4498 u100 100) u117 117),Z473,Z473⟩,⟨(R u127 Z1588 127),(R (R Z5140 u84 84) u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2367 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z4746 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z5280 u107 107),Z1787,Z1787⟩,⟨Z2612,(R Z6562 u28 28),Z2612,Z2612⟩,⟨Z3642,Z7243,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z3873,(R Z7591 u28 28),Z156⟩,⟨Z1054,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z5543 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5018 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2242,(R Z5709 u109 109),Z2242,Z2242⟩,⟨(R u127 Z3247 127),Z6955,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4548,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u80 Z1651 80),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2475 u64 64),(R (R Z5824 u109 109) u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3446,(R Z7135 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z811,Z811⟩,⟨Z1824,Z5301,Z1824,Z1824⟩,⟨Z2647,(R Z6721 u28 28),Z2647,Z2647⟩,⟨Z3690,Z7272,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7357 u28 28),(R u65 Z21 65)⟩,⟨Z877,(R (R Z4817 u76 76) u107 107),Z877,Z877⟩,⟨Z1895,(R Z5363 u90 90),Z1895,Z1895⟩,⟨Z2676,Z6748,Z2676,Z2676⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3996 u76 76),Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z4915 u84 84),Z1108,Z1108⟩,⟨(R Z2078 u100 100),(R (R Z5621 u107 107) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6854,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4266 u90 90) u100 100),Z7810,(R u1 Z389 1)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5068 u84 84),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2262,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2262,Z2262⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨Z637,(R Z4624 u109 109),Z637,Z637⟩,⟨Z1713,(R Z5206 u90 90),Z1713,Z1713⟩,⟨(R u57 Z2521 57),Z5978,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z7174,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R u27 Z926 27),(R (R (R Z4841 u76 76) u100 100) u109 109),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1954,(R (R Z5384 u90 90) u107 107),Z1954,Z1954⟩,⟨Z2735,(R Z6769 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z294,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7695 u28 28),Z294⟩,⟨(R u7 Z1139 7),(R Z4945 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5661 u100 100),Z2136,Z2136⟩,⟨Z3071,Z6876,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4434 u107 107),Z7837,Z440⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5111 u84 84) u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2316,(R (R Z5776 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3359,Z7047,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5262,Z1757,Z1757⟩,⟨Z2586,Z6218,Z2586,Z2586⟩,⟨Z3611,Z7216,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z7558,(R u65 Z70 65)⟩,⟨Z983,(R (R Z4864 u76 76) u117 117),Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z5406 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,(R Z6808 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4128 u84 84) u90 90),(R Z7741 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3123,Z6897,Z3123,Z3123⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1600 u91 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2405,(R (R Z5803 u107 107) u117 117),Z2405,Z2405⟩,⟨Z3417,Z7107,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4751 u76 76) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1791,(R Z5285 u109 109),Z1791,Z1791⟩,⟨Z2623,Z6638,Z2623,Z2623⟩,⟨Z3649,(R Z7251 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3877,(R Z7595 u28 28),Z161⟩,⟨(R Z1073 u117 117),(R (R Z4885 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5562 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6834,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4192 u90 90),(R Z7760 u28 28),(R u7 Z337 7)⟩,⟨Z1235,(R Z5030 u109 109),Z1235,Z1235⟩,⟨Z2246,(R (R Z5714 u56 56) u120 120),Z2246,Z2246⟩,⟨(R u127 Z3257 127),Z6967,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z550,Z4564,Z550,Z550⟩,⟨(R u1 Z1663 1),(R (R Z5174 u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3454,Z7145,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4780 u76 76) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1828,(R (R Z5328 u90 90) u100 100),Z1828,Z1828⟩,⟨Z2655,Z6726,Z2655,Z2655⟩,⟨Z3707,Z7276,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7309,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4788 u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1833,Z1833⟩,⟨Z2661,Z6735,Z2661,Z2661⟩⟩,⟨⟨Z166,(R Z3903 u84 84),Z7608,Z166⟩,⟨Z1079,(R (R Z4894 u76 76) u117 117),Z1079,Z1079⟩,⟨Z2041,(R (R Z5584 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2949 121),(R Z6840 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4216,(R Z7766 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R Z5044 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2251,(R Z5726 u109 109),Z2251,Z2251⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6980,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z570 u28 28),Z4583,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1689 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2490 80),(R Z5848 u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3500,Z7153,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,Z7393,(R u65 Z26 65)⟩,⟨Z897,(R Z4824 u76 76),Z897,Z897⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5371 u90 90),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2689 u56 56),(R Z6754 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z261,(R Z4010 u76 76),(R Z7648 u28 28),Z261⟩,⟨Z1118,Z4926,Z1118,Z1118⟩,⟨Z2083,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6860,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4280 u90 90) u107 107),Z7820,(R u1 Z402 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2280,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2280,Z2280⟩,⟨Z3326,Z7020,Z3326,Z3326⟩⟩,⟨⟨(R Z651 u109 109),(R Z4658 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1725,(R Z5243 u117 117),Z1725,Z1725⟩,⟨(R u121 Z2542 121),Z6029,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z7181,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R Z7524 u28 28),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4847 u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,(R (R Z5391 u90 90) u109 109),Z1963,Z1963⟩,⟨(R u62 Z2777 62),Z6793,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4060 u90 90),Z7708,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z4967 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),Z6885,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4480 u100 100) u107 107),Z453,Z453⟩,⟨Z1553,(R (R Z5131 u84 84) u100 100),Z1553,Z1553⟩,⟨(R u62 Z2354 62),(R (R Z5789 u107 107) u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z4734 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z5271,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2599,(R Z6411 u28 28),Z2599,Z2599⟩,⟨Z3618,Z7225,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z4870 u76 76) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),Z6816,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4150 u84 84),(R Z7746 u28 28),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R Z5008 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,(R Z5691 u100 100),Z2194,Z2194⟩,⟨(R u62 Z3182 62),Z6905,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4518 u107 107),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5158 u84 84) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u63 63),(R (R Z5812 u107 107) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3428,Z7124,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5292,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2635,Z6683,Z2635,Z2635⟩,⟨Z3665,Z7258,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4792 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1837,Z1837⟩,⟨Z2665,Z6739,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z3976 u76 76),Z7616,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1095,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1095,Z1095⟩,⟨Z2052,(R Z5596 u100 100),Z2052,Z2052⟩,⟨(R u121 Z2956 121),(R Z6844 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4228,Z7780,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5059 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2255,Z5732,Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z6988,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R Z4594 u107 107),Z615,Z615⟩,⟨(R u65 Z1698 65),(R Z5197 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2500 80),(R Z5858 u117 117),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3512,Z7158,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7496,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z4832 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5376 u90 90),Z1931,Z1931⟩,⟨(R (R Z2714 u84 84) u120 120),Z6758,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4018 u76 76) u109 109),Z7669,Z270⟩,⟨(R Z1126 u94 94),Z4931,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6865,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7825,(R u65 Z422 65)⟩,⟨Z1464,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1464,Z1464⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5764 u109 109) u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3337,Z7037,Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4666,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1735,(R Z5251 u100 100),Z1735,Z1735⟩,⟨Z2560,Z6138,Z2560,Z2560⟩,⟨Z3572,Z7203,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7532,(R u65 Z63 65)⟩,⟨Z971,(R Z4854 u76 76),Z971,Z971⟩,⟨(R Z1972 u110 110),(R (R Z5395 u90 90) u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z2790 62),Z6798,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4084,Z7716,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z4979 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,(R (R Z5674 u100 100) u107 107),Z2160,Z2160⟩,⟨Z3114,Z6890,Z3114,Z3114⟩⟩,⟨⟨Z461,(R Z4487 u100 100),Z461,Z461⟩,⟨(R u27 Z1565 27),(R (R Z5136 u84 84) u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u62 Z2362 62),(R (R Z5794 u107 107) u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4741 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1768,(R (R Z5277 u107 107) u109 109),Z1768,Z1768⟩,⟨Z2608,(R Z6549 u28 28),Z2608,Z2608⟩,⟨Z3633,Z7234,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4876 u76 76) u109 109),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z5530 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2936 57),Z6824,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),(R Z7751 u28 28),(R u71 Z329 71)⟩,⟨Z1222,Z5015,Z1222,Z1222⟩,⟨Z2210,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z6918,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u27 Z512 27),Z4528,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u80 Z1642 80),(R (R Z5163 u84 84) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3441,(R Z7131 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4768 u76 76) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨Z2644,Z6718,Z2644,Z2644⟩,⟨Z3675,Z7267,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7346,(R u1 Z18 1)⟩,⟨Z869,(R (R Z4797 u76 76) u90 90),Z869,Z869⟩,⟨Z1879,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1879,Z1879⟩,⟨Z2670,Z6744,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3984 u76 76),Z7627,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z4910 u84 84),Z1103,Z1103⟩,⟨Z2058,(R (R Z5605 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4246,Z7801,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u27 Z1361 27),(R Z5063 u84 84),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2259,(R Z5739 u117 117),Z2259,Z2259⟩,⟨Z3318,(R Z6996 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z626,(R (R (R Z4610 u56 56) u107 107) u120 120),Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z5201 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7167,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7506,(R u65 Z34 65)⟩,⟨Z917,(R (R Z4838 u76 76) u100 100),Z917,Z917⟩,⟨Z1949,(R Z5380 u90 90),Z1949,Z1949⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6762,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z290,(R Z4030 u76 76),(R Z7691 u28 28),Z290⟩,⟨(R u7 Z1132 7),(R Z4942 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5655 u100 100) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6872,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4386 u107 107),Z7829,(R u65 Z430 65)⟩,⟨Z1484,(R (R Z5086 u84 84) u90 90),Z1484,Z1484⟩,⟨Z2304,(R (R Z5771 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3353,Z7044,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4698 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1746,Z5258,Z1746,Z1746⟩,⟨Z2582,Z6202,Z2582,Z2582⟩,⟨Z3591,Z7210,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7548,(R u65 Z67 65)⟩,⟨Z977,(R Z4861 u76 76),Z977,Z977⟩,⟨Z1977,(R Z5401 u90 90),Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6804,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4096,(R Z7736 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z4993 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R (R Z5678 u100 100) u107 107),Z2166,Z2166⟩,⟨Z3119,Z6894,Z3119,Z3119⟩⟩,⟨⟨Z484,(R (R (R Z4501 u56 56) u100 100) u120 120),Z484,Z484⟩,⟨(R u127 Z1589 127),(R Z5141 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2368 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,Z7102,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4747 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5281 u107 107) u117 117),Z1788,Z1788⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,⟨Z3644,Z7244,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z157,Z3874,(R Z7592 u28 28),Z157⟩,⟨Z1060,(R (R Z4881 u76 76) u109 109),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6831,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7755 u28 28),(R u71 Z333 71)⟩,⟨(R Z1232 u120 120),Z5019,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2243,Z5710,Z2243,Z2243⟩,⟨(R u127 Z3254 127),Z6957,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4554 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1652 80),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z5825 u56 56) u109 109) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3447,(R Z7136 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4775 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2648,Z6722,Z2648,Z2648⟩,⟨Z3691,Z7273,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z7358 u28 28),(R u65 Z22 65)⟩,⟨Z879,(R (R Z4818 u76 76) u109 109),Z879,Z879⟩,⟨(R Z1919 u109 109),(R (R Z5365 u90 90) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2680,Z6750,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4002 u76 76) u100 100),Z7639,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R (R Z4917 u84 84) u117 117),Z1109,Z1109⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6856,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4268 u90 90) u100 100),Z7812,(R u1 Z392 1)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5069 u84 84) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2264,(R Z5748 u117 117),Z2264,Z2264⟩,⟨Z3322,Z7016,Z3322,Z3322⟩⟩,⟨⟨Z646,(R (R Z4636 u109 109) u117 117),Z646,Z646⟩,⟨Z1715,(R Z5226 u107 107),Z1715,Z1715⟩,⟨(R u57 Z2522 57),(R Z5990 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,Z7175,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7515,(R u1 Z38 1)⟩,⟨(R u27 Z932 27),(R (R Z4842 u76 76) u100 100),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z1956,(R (R Z5385 u90 90) u107 107),Z1956,Z1956⟩,⟨Z2740,Z6770,Z2740,Z2740⟩⟩,⟨⟨Z295,(R Z4042 u76 76),(R Z7696 u28 28),Z295⟩,⟨(R u7 Z1141 7),(R Z4946 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,(R (R Z5663 u100 100) u107 107),Z2141,Z2141⟩,⟨Z3079,Z6878,Z3079,Z3079⟩⟩,⟨⟨Z443,(R Z4440 u109 109),Z7838,Z443⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2318,(R (R Z5780 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3372,Z7048,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5264 u117 117),Z1758,Z1758⟩,⟨Z2587,Z6245,Z2587,Z2587⟩,⟨Z3613,(R Z7217 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,Z7559,(R u65 Z71 65)⟩,⟨Z986,(R (R (R Z4865 u56 56) u76 76) u120 120),Z986,Z986⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),Z6810,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4136 u84 84),(R Z7742 u28 28),(R u71 Z320 71)⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨(R Z2185 u110 110),(R (R Z5685 u100 100) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6898,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4505 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R (R Z5148 u84 84) u107 107),Z1606,Z1606⟩,⟨Z2406,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2406,Z2406⟩,⟨Z3422,(R Z7108 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1803,(R Z5287 u109 109),Z1803,Z1803⟩,⟨Z2629,Z6642,Z2629,Z2629⟩,⟨Z3651,(R Z7252 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,Z3878,(R Z7596 u28 28),Z162⟩,⟨(R Z1074 u117 117),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6835,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4200,(R Z7761 u28 28),(R u7 Z338 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5034 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2247,Z5715,Z2247,Z2247⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z6972 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z555,Z4570,Z555,Z555⟩,⟨(R u1 Z1666 1),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z5838,Z2485,Z2485⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z5334 u90 90),Z1829,Z1829⟩,⟨Z2656,Z6727,Z2656,Z2656⟩,⟨Z3708,Z7283,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34420 ok34420)
