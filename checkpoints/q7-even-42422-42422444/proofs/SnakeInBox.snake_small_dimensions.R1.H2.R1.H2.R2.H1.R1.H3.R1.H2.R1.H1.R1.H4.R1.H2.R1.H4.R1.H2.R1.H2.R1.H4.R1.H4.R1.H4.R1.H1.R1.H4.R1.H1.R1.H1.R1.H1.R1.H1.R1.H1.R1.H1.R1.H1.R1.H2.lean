import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29125 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008908580441292858) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 9150593976835685220424) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 76971719688204) (lf 42336231399437) (lf 42336231399437)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 125354795368476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1130507969470382092) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 111056580591636) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1040497)) (node (node (lf 31337759285257) (lf 98964503085108) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116994424628740248) (lf 1103503965503078436) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 828746999737548826) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 7453115184498247565320) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 909828285167910968) (lf 15504007335) (lf 15504007335)) (lf 3490135))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 981901275455766612) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 8781343810401557757964) (lf 7449731147) (lf 7449731147)) (lf 2040053)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 16844980244) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 8781397859094644441110) (lf 16577650839) (lf 16577650839)) (lf 3547567)) (node (node (lf 101165808427144) (lf 131953610063926) (lf 101165808427144) (lf 101165808427144)) (node (lf 9224227824150619963546) (lf 1130507971483648042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269373654) (lf 7453340377673756033056) (lf 123160269373654) (lf 123160269373654)) (lf 3391797)) (node (node (lf 10773132750418740527108) (lf 126458065109076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167501956) (lf 675614716265152520) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860028488) (lf 107758045757508) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 819738702179123224) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 1026943867457142880) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 909804096448970764) (lf 62128917192777) (lf 62128917192777)) (lf 16712130743)) (node (node (lf 83417800140907063963435012) (lf 8043699245025388494892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1130493676758532122) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 8781532967083465801750) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 1286173) (lf 1080963974583681078) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 1130507972423172152) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101313184) (lf 828753596807315494) (lf 15101313184) (lf 15101313184)) (lf 3506491)) (node (node (lf 161635054829607) (lf 14630600794) (lf 161635054829607) (lf 161635054829607)) (node (lf 57729796874309) (lf 7453232278088559411208) (lf 57729796874309) (lf 57729796874309)) (lf 62129856897103) (lf 3482023))) (node (node (node (lf 900803498022609028) (lf 10201579544) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 1130507969201946632) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 765696601867108372) (lf 14295916739) (lf 14295916739)) (lf 2056411)) (node (node (lf 117659959230615) (lf 116560312827956) (lf 117659959230615) (lf 117659959230615)) (node (lf 66524279136309) (lf 1130500274231050272) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 6272640667264605274138) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 990895282853224588) (lf 981886980462428218) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14161633475) (lf 138002265997386) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 909820588586516522) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 11879620745) (lf 131956831289446) (lf 11879620745) (lf 11879620745)) (node (lf 58829174300739) (lf 74772696924168) (lf 58829174300739) (lf 58829174300739)) (lf 62129856913489) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 13422911560) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 1080973870188331080) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 6124994649384040972300) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 1187979) (lf 136349911810076) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869924) (lf 137998105378828) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 134155184283844) (lf 6272586621870053474326) (lf 134155184283844) (lf 134155184283844)) (lf 925793)) (node (node (lf 48930482233353) (lf 8043618185729653817398) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629418) (lf 1130500274633703462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 909811792493494298) (lf 69825498701911) (lf 69825498701911)) (lf 3260715)) (node (node (lf 11476967587) (lf 117661435084876) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 693629111150739464) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 101162049798200) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 1117012563684425818) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 1117009264277127252) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 7453232280287582666764) (lf 16040714443) (lf 16040714443)) (lf 8523817079)) (node (node (lf 1812111379) (lf 837764095804915756) (lf 1812111379) (lf 1812111379)) (node (lf 65424767508503) (lf 1130493676490096662) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426882133) (lf 765694405930991638) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 1270046982634954770) (lf 8486421108292781178934) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12685107373) (lf 138000118513706) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7453232293481722200100) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 12148056227) (lf 14228111444) (lf 12148056227) (lf 12148056227)) (node (lf 15503843529) (lf 6125012661583527231496) (lf 15503843529) (lf 15503843529)) (node (lf 1630361895557480490) (lf 999910174259544138) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3228009))) (node (node (node (lf 145137145552900) (lf 837753102030815256) (lf 145137145552900) (lf 145137145552900)) (node (lf 1450033) (lf 1117019159881777254) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 720658405899026452) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2039929)) (node (node (lf 47832447000599) (lf 8855419034664868462636) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1130504671874973722) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426767385) (lf 909809595080851478) (lf 66526426767385) (lf 66526426767385)) (lf 3195157)) (node (node (lf 18143888187405) (lf 119859250413626) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 1130525564609478712) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 909818390100131878) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 12282355879) (lf 125359358771296) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 7453313342881852227592) (lf 57729259970569) (lf 57729259970569)) (lf 69826438324303) (lf 3473779))) (node (node (node (lf 1663115) (lf 8855419023669752184856) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 1130525561388253192) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 84668301131796) (lf 14430134419) (lf 14430134419)) (lf 2056381)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511308765289750364184) (lf 137999447359520) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029609626) (lf 747682206444732442) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211553)) (node (node (lf 158336117121052) (lf 8855473085556978401338) (lf 158336117121052) (lf 158336117121052)) (node (lf 46734412128323) (lf 1130534361910591562) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727093284) (lf 7453313364872084783152) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244369)) (node (node (lf 101166882275492) (lf 16643981418) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328519692063703115) (lf 675616911396077580) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7584161841) (lf 900805696709787676)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 981896877409255500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 675616916899020812) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023603)) (node (node (lf 1695883) (lf 981870489130188828) (lf 1695883) (lf 1695883)) (node (lf 103915996995749) (lf 137999446966292) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 8781343815899115896854) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847)) (node (node (lf 101715631349911) (lf 112162400469046) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559987) (lf 1130514568285077542) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913288357932669026382) (lf 8781559990880253329434) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3522861)) (node (node (lf 12013854883) (lf 13691076684) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1071931485487005704) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 882809986475393086) (lf 66528037642343) (lf 66528037642343)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 774702705905336344) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1117010363788755030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 7453313345080875483148) (lf 44535523156041) (lf 44535523156041)) (lf 8523800679)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 1130504671606538262) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348761) (lf 8781442895090918227990) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 1270064576834265106) (lf 981884781439172662) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12684992669) (lf 1130504673351368752) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 7453367401470543560740) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 15369347237) (lf 126458199326806) (lf 15369347237) (lf 15369347237)) (node (lf 15503909071) (lf 7231817306008113594376) (lf 15503909071) (lf 15503909071)) (node (lf 15906676941) (lf 1071967769371279434) (lf 15906676941) (lf 15906676941)) (lf 3441003))) (node (node (node (lf 9731907717) (lf 117657945423896) (lf 9731907717) (lf 9731907717)) (node (lf 167133284016172) (lf 1130485978969063432) (lf 167133284016172) (lf 167133284016172)) (node (lf 6107603027) (lf 792716001010696212) (lf 6107603027) (lf 6107603027)) (lf 8120901689)) (node (node (lf 1252047979033067543) (lf 1080958476085968940) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 137999044706330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7010483408616565243930) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 103914654638235) (lf 131953878499386) (lf 103914654638235) (lf 103914654638235)) (node (lf 11880144581317376901187) (lf 138001460625470) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15504023779) (lf 7453277332776530870314) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 1035927981531652258) (lf 136354475212896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 882780299124572168) (lf 57730333745161) (lf 57730333745161)) (lf 132507192058063) (lf 3375481))) (node (node (node (lf 1207006483456303108) (lf 774704906270769180) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12282405043) (lf 1130485979237498892) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 909817289648668692) (lf 1744981) (lf 1744981)) (lf 1941693)) (node (node (lf 31338296188951) (lf 136351522422836) (lf 31338296188951) (lf 31338296188951)) (node (lf 136901614297269) (lf 1130494776941264932) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 7453250302382673575962) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 123705863905425) (lf 1080966173606936634) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 138003608223832) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 909823887121399856) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 101166882259080) (lf 16644030584) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 747674506507747340) (lf 120410282221763) (lf 120410282221763)) (lf 132507124990128) (lf 837769595577647158)))) (node (node (node (node (lf 1335435) (lf 918844284475113544) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 1117004865827848268) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 6493947545257412608012) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 10805715085) (lf 85770363551772) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675319574692) (lf 138000520839188) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976631447) (lf 7453223278585886048278) (lf 122609976631447) (lf 122609976631447)) (lf 3318163)) (node (node (lf 87971199107208) (lf 123157516910646) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276699) (lf 137999850209318) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 7453232291282698944544) (lf 123710025195727) (lf 123710025195727)) (lf 3260721)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 6493929528659879837704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 8191264200311683235902) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 810731502924365848) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1080983764853407834) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 855760900920426508) (lf 62128917192783) (lf 62128917192783)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 11543593004) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 137998776270870) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 7453340372176197894166) (lf 53332287332425) (lf 53332287332425)) (lf 3293453)) (node (node (lf 837755303000948874) (lf 1035927976967716918) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 174830805049402) (lf 138000521166896) (lf 174830805049402) (lf 174830805049402)) (node (lf 123710025212065) (lf 8781559996377811468324) (lf 123710025212065) (lf 123710025212065)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 14362329174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200178888) (lf 8781343808202534502408) (lf 126458200178888) (lf 126458200178888)) (lf 62129856929895) (lf 3260783))) (node (node (node (lf 10268844169) (lf 126454038577176) (lf 10268844169) (lf 10268844169)) (node (lf 16174686383) (lf 1130494775062216712) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 82468740972564) (lf 5839151123) (lf 5839151123)) (lf 136905708437688)) (node (node (lf 118209782145171) (lf 819754095341912116) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1130534358689366042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 7453223280784909303834) (lf 122610379350219) (lf 122610379350219)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 8043699252721969889338) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 1130534361105285182) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7231979454286396899370) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 12416589991) (lf 131956697071716) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 909801897425715208) (lf 1663051) (lf 1663051)) (lf 131957436039342) (lf 3506553))) (node (node (node (lf 112710479093893) (lf 8043618171436002656284) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 1130494775330652172) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 909828284765110292) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523735103)) (node (node (lf 48932092846103) (lf 1008905281033994292) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622745) (lf 1130507971080994852) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 7453277323980437848090) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 123156108083344) (lf 123158724870216) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681115943860034904068) (lf 138004682096744) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65427989127207) (lf 8781560002974881234992) (lf 65427989127207) (lf 65427989127207)) (lf 3539285)) (node (node (lf 1342130966025822242) (lf 9150539933640156676168) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 981897982089117834) (lf 855760899175251980) (lf 981897982089117834) (lf 981897982089117834)) (lf 974931) (lf 100064887128118))))) (node (node (node (node (node (lf 286725) (lf 102263910383674) (lf 286725) (lf 286725)) (node (lf 6862972516324592599178) (lf 9150611991234194735176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 999876089398591500) (lf 44535388872717) (lf 44535388872717)) (lf 1666396739890462770)) (node (node (lf 7527046286980976582794) (lf 126454307012636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 1130514566540247052) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 111057654333460) (lf 134155184283858) (lf 134155184283858)) (lf 1040481)) (node (node (lf 48929945329673) (lf 1080962875072053300) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 1130525563267301412) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7453340374375221149722) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 3422871587) (lf 136352864600136) (lf 3422871587) (lf 3422871587)) (node (lf 117111747322053) (lf 630578719991365640) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 909828285704781880) (lf 16577847527) (lf 16577847527)) (lf 3227993))) (node (node (node (lf 873787397950750852) (lf 1117010364661170262) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 95119232770189) (lf 9150611997831264501844) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 7010483400919983849484) (lf 7449862223) (lf 7449862223)) (lf 2007269)) (node (node (lf 792721505079361672) (lf 7379535393577343860780) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638441930775) (lf 138003608223764) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 6494019608349008805910) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3383707)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1103492970789290026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269373646) (lf 909815091028377632) (lf 123160269373646) (lf 123160269373646)) (lf 3424565)) (node (node (lf 10773348923200854310916) (lf 14227947604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052547) (lf 675614716802023432) (lf 14430052547) (lf 14430052547)) (node (lf 61030076604459) (lf 107759119499332) (lf 61030076604459) (lf 61030076604459)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 9150404799263056248856) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 125352782151780) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292552) (lf 909804097522712588) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 16577781975)) (node (node (lf 83418980732527781374738436) (lf 8412670155297269645356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 1130494776270176282) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 909809593470238742) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 18143888236565) (lf 112162668904506) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316918) (lf 1103492971728814136) (lf 12819316918) (lf 12819316918)) (node (lf 15101296800) (lf 7453340380972290916390) (lf 15101296800) (lf 15101296800)) (lf 3522875)) (node (node (lf 1324114369164140578) (lf 131956025983066) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535120437257) (lf 7453250292487068925960) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574799) (lf 3359091))) (node (node (node (lf 1155211) (lf 900803496814116888) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 1130514566271811592) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 792718200033984532) (lf 14295916691) (lf 14295916691)) (lf 2056379)) (node (node (lf 117659959222418) (lf 117659824472116) (lf 117659959222418) (lf 117659959222418)) (node (lf 66524279136281) (lf 1130504672277626912) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245001371) (lf 6494001596149522546714) (lf 122610245001371) (lf 122610245001371)) (lf 3375389)) (node (node (lf 1318945) (lf 8855419042361449857082) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1130525565817438282) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 909820589123387434) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539277)) (node (node (lf 12416491657) (lf 136354877866086) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 74773770665992) (lf 58829979639883) (lf 58829979639883)) (lf 62129856913457) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 1117002667207360584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472097464516) (lf 6272568601973985820684) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2056439)) (node (node (lf 1433745) (lf 10470015004) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869908) (lf 1130534357749841932) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 6493947550754970746902) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 48932092911641) (lf 837769593363054646) (lf 48932092911641) (lf 48932092911641)) (node (lf 1414164371814629402) (lf 1130504672680280102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 909811793030365210) (lf 52232909938767) (lf 52232909938767)) (lf 3309867)) (node (node (lf 12013838499) (lf 119860458373196) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 828737101985120264) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243941) (lf 1071957873766760504) (lf 62129454243941) (lf 62129454243941)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 119856096591962) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 8855419057754612645974) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 7453250294686092181516) (lf 1827023) (lf 1827023)) (lf 8121147495)) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 1130494776001740822) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106603545) (lf 8781415873493153955862) (lf 48934106603545) (lf 48934106603545)) (lf 3260681)) (node (node (lf 1270064574820999186) (lf 918834387998048310) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12685107357) (lf 1130525563669954602) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 7453250307880231714852) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 15369281699) (lf 119861129461846) (lf 15369281699) (lf 15369281699)) (node (lf 15503909065) (lf 6272586614173472079880) (lf 15503909065) (lf 15503909065)) (node (lf 16175177957) (lf 111057654382666) (lf 16175177957) (lf 16175177957)) (lf 3342697))) (node (node (node (lf 1188989885655097348) (lf 109961363914776) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 20401496108) (lf 1117024657037197418) (lf 20401496108) (lf 20401496108)) (node (lf 12396716473473078755400) (lf 738672804676943892) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8121147481)) (node (node (lf 1252030384833749010) (lf 981879285223211052) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015642742935) (lf 1130507970409906202) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 8781559988681230073878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227925)) (node (node (lf 1279038238836817932) (lf 123157785346106) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1130534360702631992) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 8191264187117543702566) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 15503581351) (lf 126458870415456) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 828737104132898824) (lf 57730333810761) (lf 57730333810761)) (lf 69826438291535) (lf 3506547))) (node (node (node (lf 1155085) (lf 1080947480969691160) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1130534357481406472) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 828750296124751892) (lf 14698569923) (lf 14698569923)) (lf 2007277)) (node (node (lf 31337759301653) (lf 126455917625396) (lf 31337759301653) (lf 31337759301653)) (node (lf 1405189058262908952) (lf 1130525562998865952) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224362949183415074970) (lf 8781397861293667696666) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244321)) (node (node (lf 158336117121048) (lf 1035930177333149754) (lf 158336117121048) (lf 158336117121048)) (node (lf 55530505150531) (lf 138003608223824) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260036) (lf 7453340386469849055280) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3293521)) (node (node (lf 96768164659336) (lf 1032298) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175328519692063694914) (lf 693631310173995020) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129454063665) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 8781325796003048243212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056419)) (node (node (lf 1695919) (lf 1008892086894460956) (lf 1695919) (lf 1695919)) (node (lf 9002857885867424759972) (lf 137999715434516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788950) (lf 6789122477532624715798) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227907)) (node (node (lf 101715094462601) (lf 116560447045686) (lf 101715094462601) (lf 101715094462601)) (node (lf 105016045559979) (lf 137999850012710) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357932668993614) (lf 1071941381092147226) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3178801)) (node (node (lf 15235080355) (lf 131955086458956) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 5682272789415183171592) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 882809987549134910) (lf 62129454243913) (lf 62129454243913)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 9150359763266782461976) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1008926170412744794) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 828739303156154380) (lf 53331750412365) (lf 53331750412365)) (lf 8523800663)) (node (node (lf 12013756563) (lf 119858310889516) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1130507970141470742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 7010591492808599076886) (lf 66526426882121) (lf 66526426882121)) (lf 3195149)) (node (node (lf 102814874558611) (lf 8855419040162426601526) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1130507971886301232) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 909817290051633188) (lf 6510338081) (lf 6510338081)) (lf 3178809)) (node (node (lf 12148056197) (lf 14362165334) (lf 12148056197) (lf 12148056197)) (node (lf 117661570236610) (lf 7453178234893030866952) (lf 117661570236610) (lf 117661570236610)) (node (lf 15906480301) (lf 6980042832) (lf 15906480301) (lf 15906480301)) (lf 3457387))) (node (node (node (lf 10268778629) (lf 119856968712216) (lf 10268778629) (lf 10268778629)) (node (lf 20402012209) (lf 1130488177992351752) (lf 20402012209) (lf 20402012209)) (node (lf 5704933443) (lf 828744798566531092) (lf 5704933443) (lf 5704933443)) (lf 66527500640313)) (node (node (lf 1252047979033059346) (lf 94566456573996) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9076653869361651925158) (lf 137999044771866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 7453205266386399789082) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277079)) (node (node (lf 103914654638221) (lf 136351925076026) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 138001460691006) (lf 1614019) (lf 1614019)) (node (lf 15369789635) (lf 7453313361573549899818) (lf 15369789635) (lf 15369789635)) (lf 3457347)) (node (node (lf 11879637157) (lf 15033417824) (lf 11879637157) (lf 11879637157)) (node (lf 12101532535098123517960) (lf 882780299661443080) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 132507192058031) (lf 3408249))) (node (node (node (lf 1207006484530044932) (lf 100066027552796) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12550840499) (lf 1130488178260787212) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 909818389160312852) (lf 48933972369429) (lf 48933972369429)) (lf 1810621)) (node (node (lf 48930482233367) (lf 12080627764) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639129) (lf 1130496975964553252) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 765696604417376282) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 88521156264080) (lf 116561655005256) (lf 88521156264080) (lf 88521156264080)) (node (lf 55531042054213) (lf 138004682096728) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 909823887658270768) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424597)) (node (node (lf 1400875) (lf 8265060189303468556360) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 765688905285664780) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507124990128) (lf 12214951990)))) (node (node (node (node (lf 1597579) (lf 1117002668079775816) (lf 1597579) (lf 1597579)) (node (lf 1351106279510409228) (lf 112158642618444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 7010456379322219577356) (lf 6376005711) (lf 6376005711)) (lf 1859763)) (node (node (lf 11879456909) (lf 6715425585324827770924) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675520925860) (lf 138001057775636) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134423) (lf 6494001593950499291158) (lf 14430134423) (lf 14430134423)) (lf 3326211)) (node (node (lf 101165808427158) (lf 125356540198966) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015911211163) (lf 1130534359494672422) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 7453250305681208459296) (lf 123710025162959) (lf 123710025162959)) (lf 3309873)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 6789077433839769534472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 909831585313407038) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 9150395792063801491480) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 119855224012890) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 7453367388276404027404) (lf 53331750395977) (lf 53331750395977)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 131952938975276) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1130525562327777302) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 855766398478565398) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 981886983818403978) (lf 8855473083357955145782) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 174830805049398) (lf 1130525564072607792) (lf 174830805049398) (lf 174830805049398)) (node (lf 15101313244) (lf 7453250308979743342630) (lf 15101313244) (lf 15101313244)) (lf 3391803)) (node (node (lf 56628540137507) (lf 123159932829786) (lf 56628540137507) (lf 56628540137507)) (node (lf 126458200178882) (lf 6789122469836043321352) (lf 126458200178882) (lf 126458200178882)) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 10201415704) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 1130496974085505032) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 82469277843476) (lf 6107586627) (lf 6107586627)) (lf 136905708437688)) (node (node (lf 100065759912082) (lf 102266661453876) (lf 100065759912082) (lf 100065759912082)) (node (lf 9076653868811560468630) (lf 1130493677161185312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 738675006653104154) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 990895282853224602) (lf 8412670162993851039802) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 1130514570298343492) (lf 1663171) (lf 1663171)) (node (lf 1035953273856082082) (lf 7453340383171314171946) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3195211)) (node (node (lf 11879637129) (lf 136354743648356) (lf 11879637129) (lf 11879637129)) (node (lf 50033081294923) (lf 8191264170624869285896) (lf 50033081294923) (lf 50033081294923)) (lf 1080995317645164718) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1130496974353940492) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 101160975794196) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8523604031)) (node (node (lf 18143619751945) (lf 1026919678201331764) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 1130514568150859812) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 792718202181648410) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 630578715964833800) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012188368994) (lf 7453340390867895566392) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3359063)) (node (node (lf 1342130966965354539) (lf 954873080621727816) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 882782497342128140) (lf 1679437) (lf 1679437)) (lf 974899) (lf 12483387450))))) (node (node (node (node (node (lf 548869) (lf 1116994971498381370) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 1080973869248757832) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104516) (lf 76972793430028) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2056437)) (node (node (lf 7527046286980775231620) (lf 10469851164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 137998105182220) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154714497220) (lf 1071967769371164692) (lf 134154714497220) (lf 134154714497220)) (lf 991345)) (node (node (lf 48932092846101) (lf 1116991672091082804) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638576050203) (lf 1130534359360454692) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 855768597501820954) (lf 53332690034767) (lf 53332690034767)) (lf 3195179)) (node (node (lf 6644097059) (lf 13422805064) (lf 6644097059) (lf 6644097059)) (node (lf 125907840344261) (lf 8781280757807751200776) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 8191264197013148352568) (lf 16040911015) (lf 16040911015)) (lf 3277145))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1117009263874359380) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 7453205258689818394636) (lf 1695947) (lf 1695947)) (lf 2007253)) (node (node (lf 1204243) (lf 7527109346167288709164) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 138004682096660) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 7453250300183650320406) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 50029725442067) (lf 12214845494) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 1130514568553513002) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269340878) (lf 909815091565248544) (lf 123160269340878) (lf 123160269340878)) (lf 3473717)) (node (node (lf 10773348927598900822020) (lf 131955623329876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794371) (lf 8781325793804024987656) (lf 15503794371) (lf 15503794371)) (node (lf 1630363545429098570) (lf 107759119564868) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457383))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 1080990361923174502) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220488) (lf 8781559983183671934988) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16577781943)) (node (node (lf 83418980840614172431630340) (lf 8855392013067104190508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 1130496975293464602) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 909809594007109654) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316910) (lf 1130514569493037112) (lf 12819316910) (lf 12819316910)) (node (lf 1859683) (lf 7453367402570055188518) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 12282290339) (lf 136354072559706) (lf 12282290339) (lf 12282290339)) (node (lf 57730333745221) (lf 7453277314084833198088) (lf 57730333745221) (lf 57730333745221)) (lf 69826438324327) (lf 3391859))) (node (node (node (lf 1269899) (lf 954846692342661144) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 137997836746760) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 855768595756695572) (lf 14698602707) (lf 14698602707)) (lf 2056429)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 1130507970812559392) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 7453232287984164061210) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 158331889221656) (lf 981886981804605498) (lf 158331889221656) (lf 158331889221656)) (node (lf 1613893) (lf 134703731245130) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 909820590197129258) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833)) (node (node (lf 12416589961) (lf 15436071014) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 1071931485487497224) (lf 58829979607107) (lf 58829979607107)) (lf 7584210993) (lf 1116976279800709144)))) (node (node (node (node (lf 1161964990027153412) (lf 14362435670) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 6493929530858903093260) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023651)) (node (node (lf 1695889) (lf 918820094346887196) (lf 1695889) (lf 1695889)) (node (lf 1387137825643986964) (lf 137998775795732) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 7453178242589612261398) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 48932092846089) (lf 837769594705231926) (lf 48932092846089) (lf 48932092846089)) (node (lf 1414164371814563866) (lf 1130507971215212582) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451415) (lf 8191264180520473935898) (lf 69825364451415) (lf 69825364451415)) (lf 3375405)) (node (node (lf 15235063971) (lf 123158993305676) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 909801896485748744) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 7453367415764194721854) (lf 66527500755045) (lf 66527500755045)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 136348770959466) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 1026938371241181270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1958095) (lf 765688908372852748) (lf 1958095) (lf 1958095)) (lf 8121147479)) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1130496975025029142) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 7453277321781414592534) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 1270064576834273307) (lf 8486466144289054965814) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058221) (lf 138000118644778) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 7453277329477995986980) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 12148121765) (lf 123159664394326) (lf 12148121765) (lf 12148121765)) (node (lf 15503843523) (lf 6493947543058389352456) (lf 15503843523) (lf 15503843523)) (node (lf 16175177933) (lf 999910174259609674) (lf 16175177933) (lf 16175177933)) (lf 3359083))) (node (node (node (lf 145140366778372) (lf 112160387203096) (lf 145140366778372) (lf 145140366778372)) (node (lf 167133284016172) (lf 1130480481410842632) (lf 167133284016172) (lf 167133284016172)) (node (lf 1728595) (lf 747680004065902612) (lf 1728595) (lf 1728595)) (lf 8121032793)) (node (node (lf 1252047977019793426) (lf 9150593961442522431532) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 135802505322647) (lf 1103492969715548186) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297584074776) (lf 82469278318614) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162391)) (node (node (lf 1279039888305586188) (lf 126456320278586) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 1103492972131467326) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 909818391173873702) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 15503646887) (lf 15033253984) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 7453340364479616499720) (lf 48933703852041) (lf 48933703852041)) (lf 13503521126143666995278) (lf 3539315))) (node (node (node (lf 42334217805837) (lf 1116976278525526040) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840803) (lf 134699569807372) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 855771894291628052) (lf 14698569875) (lf 14698569875)) (lf 2007261)) (node (node (lf 48929945346069) (lf 12080463924) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 137999447556128) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 6494019610548032061466) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 123705863938201) (lf 1080966172667363386) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042021443) (lf 16845176912) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260004) (lf 855780692129726512) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342673)) (node (node (lf 101166211170440) (lf 136355548954736) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813212455107) (lf 720652908340871180) (lf 113813212455107) (lf 113813212455107)) (lf 132507192107185) (lf 94567328989228)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 9150621000632472748108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 6125012663782550487052) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056403)) (node (node (lf 113261375783050) (lf 1026906485403975708) (lf 113261375783050) (lf 113261375783050)) (node (lf 1098981675520925874) (lf 137999849668628) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104422856315822102) (lf 7453205264187376533526) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3252619)) (node (node (lf 101715631349897) (lf 117659958689846) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399648923) (lf 137999850078246) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357382577635406) (lf 1071941381092212762) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3211569)) (node (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 6051207670890045292552) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 909831583702794302) (lf 66527500755017) (lf 66527500755017)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 774702707247513624) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 8855473103149164445786) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434573) (lf 7231979437793722482700) (lf 62127843434573) (lf 62127843434573)) (lf 8523800631)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1103492969447112726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 7453313350578433622038) (lf 48934106505241) (lf 48934106505241)) (lf 3244301)) (node (node (lf 120409073885339) (lf 981884782781349942) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 1130514568956166192) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288977) (lf 909817290588504100) (lf 6510288977) (lf 6510288977)) (lf 3227961)) (node (node (lf 15369412773) (lf 131955757547606) (lf 15369412773) (lf 15369412773)) (node (lf 126457663258818) (lf 693629114774667272) (lf 126457663258818) (lf 126457663258818)) (lf 1080994217999302828) (lf 3506539))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702701) (lf 1130491476527284232) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 882787994900283412) (lf 6107619411) (lf 6107619411)) (lf 13872496543862660726840)) (node (node (lf 100615582834835) (lf 1116987274044571692) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 1130525562596212762) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 720660608680460314) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293463)) (node (node (lf 121506840682637) (lf 12483280954) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1130525565012131902) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 828755795830571050) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 12416508069) (lf 126459138850916) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 882780300735184904) (lf 13490495625) (lf 13490495625)) (lf 131957436235982) (lf 3449251))) (node (node (node (lf 9887797121271134789636) (lf 819740902544556060) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12148170915) (lf 1130491476795719692) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 909820588183601172) (lf 46734814781461) (lf 46734814781461)) (lf 1126034063100707004)) (node (node (lf 31337759301641) (lf 954862085505450036) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622839) (lf 1130500274499485732) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 765696604954247194) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 1008894837687255184) (lf 117661166649416) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042086981) (lf 138003608305758) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8191264192615101841456) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 58827831877675) (lf 8855355999663247949896) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 792710503452540940) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175186096) (lf 918834388870463542)))) (node (node (node (node (lf 1335443) (lf 981896878281670732) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 1117004866230616140) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7453178237092054122508) (lf 7449747535) (lf 7449747535)) (lf 1728691)) (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 138001460477972) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 7453232285785140805654) (lf 16577716439) (lf 16577716439)) (lf 3350935)) (node (node (lf 101165338640520) (lf 126456051843126) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029098) (lf 1130500274902138922) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099727) (lf 7453277327278972731424) (lf 122610245099727) (lf 122610245099727)) (lf 3326257)) (node (node (lf 55528357404707) (lf 123159530176596) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670170696942895236) (lf 7010438362724686807048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 8781560010671462629438) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 810731504266543128) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1080983765792981082) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 882782498684698636) (lf 62127843418185) (lf 62127843418185)) (lf 16712130791)) (node (node (lf 46732801155093) (lf 136350985551916) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1130534358420930582) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 7453367393773962166294) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 8043618171440365453450) (lf 1080963973644107830) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1432213954964701238) (lf 138000521297968) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123709958095008) (lf 7453277330577507614758) (lf 123709958095008) (lf 123709958095008)) (lf 3440955)) (node (node (lf 161631833481250) (lf 125358956118106) (lf 161631833481250) (lf 161631833481250)) (node (lf 1646665) (lf 7453205256490795139080) (lf 1646665) (lf 1646665)) (lf 62129856929871) (lf 3309935))) (node (node (node (lf 13490069641) (lf 131951596797976) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 1130500272620437512) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 82470351585300) (lf 14430150867) (lf 14430150867)) (lf 136905708437688)) (node (node (lf 117657945956498) (lf 109963242962996) (lf 117657945956498) (lf 117657945956498)) (node (lf 1515577) (lf 1130494776672829472) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 738675007189975066) (lf 121510733373595) (lf 121510733373595)) (lf 3244315)) (node (node (lf 8117414157133615939724) (lf 8043744288718243676218) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1130534361507938372) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 855777393594843178) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 12416508041) (lf 15301853284) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 909801898499457032) (lf 50032947060803) (lf 50032947060803)) (lf 131407076245678) (lf 3187075))) (node (node (node (lf 6346382602072256233604) (lf 119857237147676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1130500272888872972) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 909831583300042772) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983)) (node (node (lf 31338296188949) (lf 1035926877456089140) (lf 31338296188949) (lf 31338296188949)) (node (lf 136901614280857) (lf 137999715794980) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832803997) (lf 792718202718519322) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 5534653800828964536328) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238713586335782) (lf 855785090176237624) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3408215)) (node (node (lf 1342130966965346338) (lf 963880279876485192) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388921925) (lf 909804095509004300) (lf 44535388921925) (lf 44535388921925)) (lf 811091) (lf 918836587893719098))))) (node (node (node (node (node (lf 286739) (lf 102263910547514) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 9150666034429723279432) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495237412451287052) (lf 1071933684510261260) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007251)) (node (node (lf 2211918) (lf 131951865233436) (lf 2211918) (lf 2211918)) (node (lf 31339638464533) (lf 1130525561656688652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 130849266335764) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 991329)) (node (node (lf 31338296188937) (lf 102266795671606) (lf 31338296188937) (lf 31338296188937)) (node (lf 32439015923739) (lf 1130496976098770982) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 7453367395972985421850) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 11208532131) (lf 116561923440716) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 675614712372822024) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 909828286778523704) (lf 16577781927) (lf 16577781927)) (lf 3359067))) (node (node (node (lf 872488965) (lf 119856096428122) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 116556689129556) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 7453223273088327909388) (lf 14966972619) (lf 14966972619)) (lf 2007221)) (node (node (lf 1543675923) (lf 8043618180232095678508) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 1130488178931875862) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 765694405394120726) (lf 48934106603593) (lf 48934106603593)) (lf 3211529)) (node (node (lf 50031738724379) (lf 8043699250522946633782) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 138000118448170) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982670) (lf 909815092638990368) (lf 122610177982670) (lf 122610177982670)) (lf 3506485)) (node (node (lf 11611185315) (lf 136353669906516) (lf 11611185315) (lf 11611185315)) (node (lf 14430101705) (lf 6051225685288554807304) (lf 14430101705) (lf 14430101705)) (node (lf 1630363545429098538) (lf 111056580640842) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3178857))) (node (node (node (lf 40133852209157) (lf 9150422813661565763608) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040583343) (lf 1080990362862747750) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771788) (lf 76972793987084) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16577650871)) (node (node (lf 1237015) (lf 954857687458938924) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1130500273828397082) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 8191264178321450680342) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 138001057972280) (lf 12819284142) (lf 12819284142)) (node (lf 6913040483) (lf 909818389563260966) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 15503515811) (lf 14630764634) (lf 15503515811) (lf 15503515811)) (node (lf 48933166948361) (lf 7010591485112017682440) (lf 48933166948361) (lf 48933166948361)) (lf 61030076833871) (lf 3424627))) (node (node (node (lf 1400971) (lf 963853891597418520) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 137997836812296) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 909811792090447892) (lf 14430134467) (lf 14430134467)) (lf 2056413)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (node (lf 1405154423445291032) (lf 1130514567882424352) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9224371956933029675162) (lf 747682205907861530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178785)) (node (node (lf 1297089471455658008) (lf 1008908579568877626) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 55530236715075) (lf 138002266128458) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603336999258325028) (lf 8781559999676346351658) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 828759099600830600) (lf 16107044970) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500821782594) (lf 74773770731528) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 62129856716849) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 14630871130) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 954875279644983372) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 7453160222693544607756) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023635)) (node (node (lf 1433739) (lf 9150566931048665137180) (lf 1433739) (lf 1433739)) (node (lf 1387139475112755220) (lf 137999044263956) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12618104422856315822162) (lf 693636811892932630) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3195139)) (node (node (lf 88520954929289) (lf 109963377180726) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 1103492970520854566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 909811794104107034) (lf 69825364451407) (lf 69825364451407)) (lf 3457325)) (node (node (lf 11476983971) (lf 126457528238156) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 74772159561736) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 882809985938522174) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 117656200757334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 7453277316283856453644) (lf 16040845519) (lf 16040845519)) (lf 8121147447)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1130500273559961622) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 792716004769005590) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 10404369013426366930962) (lf 8486484158687564480566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12685058205) (lf 1130534359763107882) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 7453340379872779288612) (lf 6510338129) (lf 6510338129)) (lf 3424567)) (node (node (lf 11611185285) (lf 125358687682646) (lf 11611185285) (lf 11611185285)) (node (lf 15503909059) (lf 7010456377123196321800) (lf 15503909059) (lf 15503909059)) (node (lf 16175177901) (lf 111057654448202) (lf 16175177901) (lf 16175177901)) (lf 3391851))) (node (node (node (lf 145140366901257) (lf 116558433779736) (lf 145140366901257) (lf 145140366901257)) (node (lf 167133284016172) (lf 137997836255240) (lf 167133284016172) (lf 167133284016172)) (node (lf 5839167571) (lf 765694402843820052) (lf 5839167571) (lf 5839167571)) (lf 8121032761)) (node (node (lf 10256777044238889312274) (lf 9150620983040286703660) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 135801968320663) (lf 1130514567479771162) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1071939182069088278) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 88521223397517) (lf 12483117114) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130514569895690302) (lf 5570650179) (lf 5570650179)) (node (lf 6913024067) (lf 8781559997477323096102) (lf 6913024067) (lf 6913024067)) (lf 3350935)) (node (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 855758701897170952) (lf 57729796874249) (lf 57729796874249)) (lf 13503584177088541540430) (lf 3252619))) (node (node (node (lf 1206988891270258692) (lf 83571340296216) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3959840787) (lf 137998104690700) (lf 3959840787) (lf 3959840787)) (node (lf 8043744303020015894674) (lf 909815090625380372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1941725)) (node (node (lf 18143619768329) (lf 131953475846196) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 1130534359092019232) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 7231889373497756303386) (lf 14832853205) (lf 14832853205)) (lf 3293473)) (node (node (lf 123705863938193) (lf 102263037968442) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 138004682096720) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 7453367408067613327408) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445)) (node (node (lf 101166882275464) (lf 16107159664) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 738667307118788620) (lf 120410416455883) (lf 120410416455883)) (lf 16175186156) (lf 1116987274916986924)))) (node (node (node (node (lf 1204363) (lf 1138814) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 1035940072937799756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 6272586616372495335436) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 9731940489) (lf 9150620974244193681436) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296319140) (lf 138000118136852) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038163) (lf 6125057705276382412822) (lf 14967038163) (lf 14967038163)) (lf 3293443)) (node (node (lf 828750302635278472) (lf 119858981978166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911276715) (lf 1130525563401519142) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195735) (lf 7453223284083444187168) (lf 123710025195735) (lf 123710025195735)) (lf 3244337)) (node (node (lf 15235113123) (lf 13691240524) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 6272568599774962565128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642341) (lf 909831584239665214) (lf 66528037642341) (lf 66528037642341)) (lf 3375461))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 1035947769519194202) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 7453340366678639755276) (lf 62127843434569) (lf 62127843434569)) (lf 7986798679)) (node (node (lf 945853788618670227) (lf 126455380754476) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104703966975552176150) (lf 1130514567211335702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882073) (lf 828744800714293270) (lf 66526426882073) (lf 66526426882073)) (lf 3260685)) (node (node (lf 120409073868947) (lf 1026920779055136822) (lf 120409073868947) (lf 120409073868947)) (node (lf 174826577150006) (lf 138000521101360) (lf 174826577150006) (lf 174826577150006)) (node (lf 53332287299617) (lf 909817291662245924) (lf 53332287299617) (lf 53332287299617)) (lf 3277113)) (node (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (node (lf 126458200129730) (lf 693629115311538184) (lf 126458200129730) (lf 126458200129730)) (lf 1957999) (lf 3162479))) (node (node (node (lf 13490004101) (lf 125354526933016) (lf 13490004101) (lf 13490004101)) (node (lf 132503030849709) (lf 1130493675550572552) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 909809593067159572) (lf 5839151171) (lf 5839151171)) (lf 16712122612)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 137999044902938) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 6125057707475405668378) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326231)) (node (node (lf 846764701413228684) (lf 8043681238323460374586) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 138001460822078) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 828755796904312874) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 11208532105) (lf 15301689444) (lf 11208532105) (lf 11208532105)) (node (lf 13490487432) (lf 909801896888844296) (lf 13490487432) (lf 13490487432)) (lf 131957436235950) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 7527109337371195686940) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 1130493675819008012) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 909823886718533652) (lf 48933972254741) (lf 48933972254741)) (lf 8523735135)) (node (node (lf 48929945346057) (lf 981883683269722164) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297241) (lf 1130504672546062372) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305037) (lf 7231916395095520575514) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 123156108116112) (lf 119860189937736) (lf 123156108116112) (lf 123156108116112)) (node (lf 97926681079912863791333380) (lf 1130534363252768862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 909823888732012592) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 1342104577746755618) (lf 9150503904843137646664) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 981897982156300426) (lf 828739301008375820) (lf 981897982156300426) (lf 981897982156300426)) (lf 16175169712) (lf 981884783653765174)))) (node (node (node (node (lf 1597587) (lf 1008918476045942860) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 963886876946251860) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 693631314334793740) (lf 6375989323) (lf 6375989323)) (lf 9224480056518695862450)) (node (node (lf 11879456905) (lf 819749698637578284) (lf 11879456905) (lf 11879456905)) (node (lf 31339772796967) (lf 138002265882644) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967038103) (lf 747680006884605974) (lf 14967038103) (lf 14967038103)) (lf 3514795)) (node (node (lf 828750302635278472) (lf 12214681654) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 1130504672948715562) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 7453313356075991760928) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375413)) (node (node (lf 55528894341157) (lf 125358553464916) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 7453160220494521352200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 104459510874174) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1117012562812010586) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 909804095912099852) (lf 62128917192781) (lf 62128917192781)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 11543756844) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1130491477735243802) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 882787996242837526) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 981886983751221386) (lf 100064014712886) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911309487) (lf 1130534360165761072) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095008) (lf 7453313359374526644262) (lf 123709958095008) (lf 123709958095008)) (lf 3473723)) (node (node (lf 161635054706722) (lf 126458467762266) (lf 161635054706722) (lf 161635054706722)) (node (lf 48933703852101) (lf 7453223270889304653832) (lf 48933703852101) (lf 48933703852101)) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 13490135177) (lf 136349643374616) (lf 13490135177) (lf 13490135177)) (node (lf 132503030833297) (lf 1130504670667014152) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1071939182068416532) (lf 14698586323) (lf 14698586323)) (lf 16712106168)) (node (node (lf 963870386017198226) (lf 112162266251316) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772813337) (lf 1130496975696117792) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245066955) (lf 8781388854094412939290) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 990895282651873420) (lf 8265123232001670463546) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1859779) (lf 138002265931850) (lf 1859779) (lf 1859779)) (node (lf 57731139264581) (lf 7453367404769078444074) (lf 57731139264581) (lf 57731139264581)) (lf 3457357)) (node (node (lf 12416589989) (lf 15435907174) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 8781559980984648679432) (lf 58829979623499) (lf 58829979623499)) (lf 1974385) (lf 3219847))) (node (node (node (lf 7526974222789667537028) (lf 123155772080156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 1130504670935449612) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 111056043720724) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1040505)) (node (node (lf 48930482233365) (lf 1116991671688314932) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622809) (lf 134701180977188) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 7453313352777456877594) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 2885984291) (lf 13422641224) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 5682227753418909384712) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 882806687940509752) (lf 16040911075) (lf 16040911075)) (lf 3424599)) (node (node (lf 102816082665643) (lf 8855446071655795523656) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 76971182817292) (lf 44535388921869) (lf 44535388921869)) (lf 811059) (lf 981886982677020730))))))
set_option maxRecDepth 524288 in
private def p29125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29145b54ecb948a2a1a722c6031c8a1e5a764c67714753b1e2df85b914753b1601f807c9d8706047178ec183f21be4756c7df0e093a5674a86fa948b10ac75649698cc625a45224df7962237dc7174ebf8d761f743584ebd80c600e403e4ebb8cd2199c01c815e8d3b021c34e86c49d732cb45948653163d3ade37b8e2e9c7738ec1274eb58d1a3ace35d80869d63109c2934eaf82f6082a717c181037d25a60fa89688d2b38bc0318e9316121a541114ead8cc23ab2755c6bf010d390e00e820a8d2b390c33180870d7e1a5437d8eaf053a0d2411f8b1d03023aaa757c663037a39040bd8b1d047e082a717c6631c5e0d0a756c49f0a4d3aae0df857716793aa6309860b0b1138be74982231c5e2cda721c661084237e459a4e2f961238bc7218b1d03020a740de86fb0d2a3a9e35f841d010d38fe0328e3e96db179c2f18b6c9d4b37e45674ea3809200040654251883a0942750c06f04961acc74fc7df0e293a7674b80868e371c6c0434e9b8f9e1b4274cc9ef13ce17144f04e978da23a563e786be8e371b046f580ca84a3021c2f386c304a21a6634c871a9d27090c73042e7850e03ac17380cb0e663a463ee86cc9d1f00ac0778e8d809238de0438e370d493a2e3dd86de9d13198c0c7820a9ce708fc1a24e299bea092a111ce73044638a43348665049208b411f8e609d0f105c04a4e83853a0d0a078c0f11695394e72986f69d0305040b94e339c6a2dba111ce67053a38cc7148e8114d6088c5978663068a090c58d8aa51c8200a437b868d0d4a3a0c0248b4b01d20afc55e4e85829e39a2741c6a5154a00a408080489d03198c1a18e331c52089459f81d71636088c5978181041a0a740de86f70d1a2de4389824f0bd62dba73ac7dd0ded396e3ef86da9c6738a473c8e2f8cd21994331822f0466019c11f8189041538a67218b2f1c5238cc73c8b3f04222a2c04c8e43165e38cc73c8b3f1c5208445458063041e2c1401f8e5b169601f4552814f15b239d40a08e2e9ceb04145b94e2f954a02a47178abd1cea032c36886950d7e021c73e8b691c9310645b74e2f9c5e39f45b484d116ee127c33186611c92149a73ec6611bf138be3308e7d1c5d39fe3ef86bc9cfb2a940548b6f083204ac348c6db0d2239ee35e80869cf3198c73bc239068939d672d8b4b0cc60a74152834904862c6a738c68d1cd71b9c0b34e3395de39c473581411cd238cc56c4e719cb62bbc5a5810b16e539ae7218b2f1cce39ac1658b1b03020a747388aee9ce7398411c8b3e9ce306f40b286f70fba1b9a737c165010e39b671b86e69cd7396c73386630c2e182c16b8243068939a6331866100ca04ea733c6630685399634686a50091396e72d8e618cc60d1272dc6630686022c0478e43165e38a411c8b3f041e2c141088a8b007e01f41218b1b03020a7415f8abd03c629ac7308aef029e396a730c1bd0dee1a343528e6101de398e00080489cc303bc0658e5f837a397636987bb0df9396e56c80ab154a078c53580e9005239660658e57809239563668e538fba1a92728c7df0d9138a633088b31c5222fa722c7e30f85390e33180671c8538a6714866306860d1414e82cb047208fc58d8b3f165e06040de86f70d1a1c4c340824c9c53198c3308abd1c8a2ddc1a28093047e149c597848b1ca202940558e289bc701a46f14e45957a198c330850d1c96134456c8065027e39140528b2f1ca3198c1a18345053a090c0698b1b1c9f1b540c081bd1c9b1a6437f4e4b8cc238ba724c09306891ebe3f087ae9c8f1bfc04386990d8538fe33186611c7d39163318e43847e081a720c181037938fe056813e9c7b092c71dc0871c731c4c71bc7dd0d7538d6330824b0e261a3435d8087083238ba719c143154938c6330841f1c5f37e45b44e2d81160d22715c08b068938a656c8e278cc61984712c065027d386621585268fb3185430583b5076e10ac25147318cc6091c1a244818c4a0e0c27d84808d431a8439841939c321ce20c8c1910326187a34fc69f0fb1388e06b82d68e431f843904e1f8c4e387a710c637091d387e13882949c3b188422e848285fb0cac17e472b8fc61caa17ec62104e60bf414a4e1b8c4a117427e84829c331f8c38f4e178c4a09cc14a4e1581920ad23e3c7c70c051dce3ea87729c27188432c46a38d461e1c2694e118ede383e3f187869c1b188432b477b8fc61dea391c7d50e45382e00e801f0ab5382627f807702de0572258c63b096203242484203847e080a703c23d040938162538e03889e11e2700c011003e0e626ffc31f0646019c0c4823f040908860c48221040537f624f8497016d37ee1ad8dc89bf301a4212835b07f137de1278df58dee37ce3ee87128647198c1914df18856127c28f4def8fba1d126f6c3b50c860eca6f5c7bb0da537a619382730525379e04880228317062c0c6861e9bcb10941d94de3884e0fe26f0c6570c7a18fc1dd4ddf813a043c0b94ddd8bde17dc11d8ddb885e02526ecc4f70821375e30686190945375631e865c9ba710642234dd189ee10526e7c8bf065225526e6c5b30ce9197e310865e9b971f743b24dc980d210941f94dc794c613445344dc58c4e06d42b94dc389fe0cc433a4dc189fe19d26dfc7d30f331f843cc4dbd89ee19d26ddc3df09ad36e62308463004536de0c7823d03a136d6281845509a5) (q (ReplayFast.packedGroup 6 0x8ec2f74f3b8152029c5618e3f15553ce658e830516653cde03387ec9e6b198c033821d04113cce77a81649d1f184c3058e8e9e6301bc0258f2f9de61ad2796c0ab01953cae18281f69e5319a43328663046608c4793c23504151fb633187ec8e771f8439d4f258f761c22517c67f145d3c8e0fc8f1d80de3c663858ed78f221ae2744c68113d523f6031809b044a3b1234ec69d0ed91fb60c7823d04151a5e3c88696827b004401c816102791a7e34f87768ee32b2c71f8ab284db1f843b8413b84da165c73088fd1d123c6459987ed0cd2199c3308663027e04ec00e801f02c23c8c76b8f2516b23c7420b842107f22d3a792c42d1e4319947874ed796662c843f6866101260fe45a78f21048a2c3476181810aea07e42ea87050bbe3b5a790cb331e422d62791c6610cc623ec105807b012609041fb8b59169e3c862108f1d9e3a38ea78cc7ed1d122ccc3308663027e04ec742801d02822a0454e802f00de1acc3ef87151e32082c120824f16b23c762f38b509e3319a4332822f11713a2671f8f170fda19a430b860b0cca0b6c16a81c91d12075411688b891fb398456588fd1e2d37ce3818df3049523f647e859704da0a740e48ac31e32090456c8ac704a22b424b6c5e712d93c665628edd83023b067608e4091fb39842cb826d1dba1fb47448f19039a22e433486050c16199411681d50362196456b89d711fa277a78ccacb1e2f198c78e894e8fdb19a4332806700c608bc3f64eaf8cc639040de8eaf15893b767308edd0b2e2b1c1368661138227ac71e850f148a2b5276ecac31596185c3058663154e0b6c1578f1d1215165e1368e61061a165c56588b91e3a095412e86170c163b740e682d31e2e2b5a76ec5d71dba2b622cbc30d0c2e182c71f859703b20b6c78c8f1d9e4e247a78cc59716ae3c5e309860503be19942b681d90c1622e44eb825d04aa279c2c58e8f13bd165e71f859704ba22e22cbc6170c160b5418686050c26199448f89e713d60cd45598b41054a2c340e986590ada2d5c4f4859713ad3a3e2c4842d0bb1399e3e787398df63902136c26d061b198c4a7426d9cc209b2154c269051109b6154830d04da2ccc39c81df1e562be239cc30d05523c94565426d85520c345658e3f1566083447d8b2104da1ce43f1871f041e2a740538f1d04d20a2416e8f2485530c34136873d0faa1cbc39c87e30e3e083414e826b1e4238fc7338ab311f62c847478b0d1e2e2d041548f189e2f07540ec8af9041e2cca747c29d1cce083447d8b211c7e2acc1528b411e2e083c1098b3315020794530809b1c7e2acc03286610cc604fc742801f15ca3a3c20b809507f208ec78dcb4f08422d6247dc0650cc623ea78bcb4115f20a240f18a611e2e38fc5598a9d014e03a478d8ed49e3338fc14e8e67156618143058b0d05660b747918af903ae298432c8f1701ea012435387df153a1b240538f1905c227a2791c6170cd2181416e819b05260a747338a9d050e23b2790c29d061a198c5658f1506910c36793830c91f7082446cc01d1c4d0c3647d83330c2e182c18688d91c7e3c8246cc20d0cc62b14791806704df05ec104426d8c2e182c137833311f60c3c136826b04d23c8c71f8f2911b2075416d891e91b338fc33486050c2e182c16a829511b13ca633486050c2e23b448f82ed05253c8e10686610cc62b140338209040e00840c7809304820fe45618ad9159e06f42108e4691ff1b0c04348fb86663c8c79388fb11fe07540ef8ac315ae2b1c72086f70fba1c4c12985eb15a123fe56486050c16196456b89e90ca62b4a47ec58d13d123ee33486050c2e184c305866515823cac149891f05a6073432c8ad70ada3ca447d88fd0b1a23fa795c6050c2619942b6891f05da23b4794c19f13ad3c8e7918f27866a27aa791c3331e453c9671f86170c163c82791ce3f0c2e182c1868f2185aa247a186c9eb123e0bd433f89e884df0c2c186826f04d609a478ecf1d1cc208345658a611c7e2acc78f8a81012e3af40a78a9d15ca039c71f8ab3153a032c36686d30fba1eec36386fd1e32390401a8b0d03ae2be278fc21304222be40f08b329e3b39845658e3f15662a740748f1700923c6e35387df0d923c6603286610cc62a74060814102753c5e0148a9c9cc3398478ac24704721a52789cac50b462b3a6e3cdc714a53c46332842f1e1f17dc2ec4f0d850e0682785c41f12d13c2615f83489e0f025c75e4a7594ea3c1c537814314e53c1e0a48145151d29d65488abf028e29d2549ca9301ce2aa2782c2bf01b53c0e08a809d02e53bb61348eec9e03021c73f87049def1f743814a779dee29dc53d4eff8cc237e45924e95810e3a547204efd8f9e1bea77dcaad152e296c77cc0e901953bde10a821115e53bd63758ef38f9e1aa2778c52902d13bbe2d18b109d9f198421089689bef021c74b80d28d2b3a4c3308ecf0d2a25a66fc8b108d2b3b3c11186951d261994309860b0be2162473e8b670bc615dc730823f164a25a46fb4eed8512064c1854eeb8fc61ce2774c0e9152d3b9e1ea80609dcb03dc5b04ee39c8e0702770c9e91dbf19fc4f54edd93be3a642df89ea9db705f40df4ed98e0a3b5e74f824e94ef083c53b493d927e24f42df89389dab00a40244ed38bc63a62768c7df0d653b3e11184210d2a1a36759868d0e2617962f282529d9b) (ReplayFast.packedGroup 6 0x3f96330842b0a4e122c7f280ab019a03dc5b94feb846e3d7a7f4c661024a10ac29185290a4e122c3ec80870d7e1f3c36886bd0fbe1c1435d87dd0eca0c142808b15030207f41ef82bd1fca3ebc2ea85df1ba63f9e7668ab89fcb291455e4fdf800a01327edc2451e1d3f562ba8fbb9f761752774c42f16dd1f6673e8fd50fb210742108b5e8fb3049433080870d7e1f3c36887d91e6e29142158aad0a4e02ac2458ee901991f660928fd71fb6049404386bf0f9e1b443ec8b158cc229142158aab0a4e02ac24580cd01ee2c523ecc067010e1afc3e786d10d761f7438983330cc2198c7ef80930a4e122c5228b390fb23f8e1048fe1841a092a3ecc6bf0f9e1bec35d87dd0d4a00840bd8189037e06f42ba82af0fb22aa41de8b5896733d3c59c8aaf01ee03427efc0670cd2199c33086650cc6081c1058189046610ac29180950132150a7eec17b1c8d3f6e0338125046a3f6633386610856148c04a80a10a853f5e3308b07148a10ac7e98aac9fab04947e78b691c922cbc03387ed16361984522842b157a3f4e29380ab055e122c6fb4f618d7e1f3c37d86bb0fba1a9459780670fda2c6c3318f61046a05f47b1820b037a039400e829d055e036c55e4fcf885e3f3c7e8c2451ebd3f3e2178e93148a3de45838fcd96522ab47e5c0f71f930abc72c4fb38cc210bc293848b148a3de458382bd15593de633282411e1d3a4e330842f0a4e122c2918667047629142a180a1012a019c5928b07164e2ab420c82bd81560abc6fb41258cc237e4092421f846a087a092c2bd16c604945aa8fb30d1b39e434a41259f660af45bb81251e6e25bc59543dd83fa001c09441259f660af45bb8421010e1af43ef8705162e049459585a3060a06040fe4125857a3ecc5bb8421010e04943468b3a824b019c35e87df0d1e1aec3ee86b1057a198c11a821f040e082c543820d02f6009c3a5806f07ba04940064b59805601324b8c35501361052111c22316b10af63308df905791d2e0138072857b3ecc2688e31057a021c36087bb0e9625c45928e931e2a2d3a749c4d11ef22da24b8ce3116be021c35d87dd0e262da411a8b35100f179c12942bd89a23ecc5b48e31057a3dec59280870d7e1b043e787bb0df61d2c7e488071d262d3a403cb5f16d2199433183050cfa201c04a8967014217cc59a85e712e1259e5af86670cc614fc573853112cd3f263318b111ef22d3c1a48fc1853a39027bdc66300ce1fb41058b11004205ec0c48afb010e00ac35d8e470fba15d47bd42bd89a23ecc71886631f822c9404386bf0f9e1b4437d8fc91f360d2414e8e4116220b2c15e8fa3168a02ac07a80ca9f9313445b48b5f0cca0c1433e85ef0cc625c42f08b669f8f14ec0bc4fc181223ecc2688e310cc61fb41058b11003a05ec0c48afb010e00ac35d86bf0fba1f3c35286fb009206f4072829d01b60d247d182af169d3ece3308df91f653ef677987069f673ecc5b18b6b08323ef4049823b048a090459d8b171f822caa7e1c71304a53ef67d98b6b085a3ef459585dd0aea3ecc5b184191ebe3e0458b4fbd8bb219943318067040e025412f85f69f27198c10581891f262c0a7d9cfb3048a08ec04984d10cc23ef46fc8fc29f8b1d942224fc396be2cd4588841b1f8306047dfc0871c8e1aec2ba87dd0baa1c4c7dd4fbd9f6609042688efe900314c44004fb98302070a7c2c2111f093ece33386610cca3ecc7de806908523ee41fb4fbd89a22d7c20d80870d7e1f3c37d842d0bba15d47af8e2f16213ece2688fb31f6a3bfa7d9c663164a019c3f6820b02f63eca7ddc5df04a53ee61fc8355082a025404d8f209f6f15d421685dc9f6b198c033824104160084330842907f13ece5af8b11085a106c7d8c5dd1f5f15d47234f93810e00ac7c94fad96aa3eae7648b4e9f532af45ac80ab1f4f0c140984fa595662adc7c483ea9ebb19f47ae496f860a198c4b74fa39576134455b4fa196ee13447254f9f957a108455b4f9d9e6e3d7c77f8421165d3e6e3308b551bf213445a74f999dfe13445954f978cfa0cf27cac0871f271aec3ee86a500993e4607780cc9f1f04ec7898ad887d7168c1f548918cc219f426888908d8b1b140434f8d8a62372a7c5cef30ed125be2d1867912dd3e261828009001604c41f281fc9f0f083c5904f85860a22827c1cac51f0306047234ea58cc2107c7524e39810e38e41294f7f860a257a7becdf916c53dee3528f6c9ef319f418283389eef168c4b04f7589460eea723ce47037d3b262d18ec89ee710640434f718b462c827b7c5b70d293db61da83bd00991f862bb8b568f8b1f843e286029daf01bc76b86fe9ed719843318917138e0cd44a44f69860a0cda7b3ce37009d3d961a983b28a43122c29485209ec700ac0244f61965e3cd45824f5f8b0a17727aec5a316c53d6e0148a949e1719847854f5996420a8c58f4f57969e0a8c5a24f558a62112272ccea30f221bfc0de800700063962751c6ad0daa3a8a718c4231c613d4e3dd874a9cdb39b40b54e659cca1aea7a8c41f010d3d3e59982af155d3d360558305055e04a47968f4b9d361b7273fc00d010e39fc3474f498f221c2a7a3c23b0bb93d167a28ad89e6b062479a4f45860a2cba7a1c7cf0ead087e0318663043e081a7a0c33702521d343c886e09e7f3afc0434dcb810e11246e586ba9e7b))) (q (q (ReplayFast.packedGroup 6 0x8dc79b812516523d7c04386bf0f9e1b445a88a89164e19843318aa0965310ac2168b2715d22d444138afd8cc2198c182867d12c92ba62168b6e95430c144b2867d16dd1bc633e89c68a5f150c291430d9cf214bc1f58237024a198404386bf0f9e1b441868fd11512088c5aa8df91fb21bc45a74a89846e3cdc09286610cc6209c293882b11230c143ff8fd89057122c24f8aad165202ac07b80cc904f19843318b2b16ee37e41828f7716c50c361f580871e6e04943308827061a2c841118df91f55209e2978fd107d50c3629783eb046e3cdc09281230cc2198c18680a1012a1ffc415867d1e890c3636087bb0f1e14041f58f37024a1984331830d0cfa259428883050a622b7a40ec3ff103914be1f582370cc60d141f58f37085a0494330852f1642088c6fc842b1f5914be1f58f37085a021c36087bb0f1e049433086650cc62d742978827060a25844b285bb0bde258a413c42b165512be0548aa487d7198c73b83eb095e2d42378c66100ce3dc441344af87d6049433086170c1612bc3788e931bf2291416d8f9f16de3b3c15789350b9224c2378c6611bf22dac20f8b5e895f12bc04386bf0f9e1b4458a84af07d610ac33085270916140415e8fe6895f0fac3788a89010e1b043dd878f024a19843318df916de12bc18289611eba2592257c6611bf22dac2578eff046a3dea257c1250cc219f428a882b0a22224404a8235024a19843058b291c1a12bc51f4891824619a4333809b01423fc4574815d028a2242544c23b0bb23fd45898b2703023ec2378c3eb024a19843318091012610b404386bb0fba1ac435286f116d62dbc33e8965060a2c9c7f88f350416081c0138afd02f608347b181a100de02e455043eb87d62a247b38417083a10647fd8e4a9ecf2a241f586610856149c2458ffe95130fac0928a89083a10647498e4a95130fac09286670cc22a24293852309163a4c04386bd0d7e1f7c3e786db0e0a1d6c3688fe5162a37e452282bd1f4a150c7eb80a11ec3019c11a80949d9301a41fb4e938cc2198c11d8df91fb23a4c5b8c3050ffd2a2621583ea92af3f7c1f343eb824a19845b8850907d62c346fc8b4f1512088c04386bb0d7a1f743ef86a50eb63d9c1a5800b1fbe0ef44ab4a89847617742ba8b570d1b0f3c7c945098cc2106c20c8f7c87d72dc409286610cc6142404386c10f761e3c1f58b17163619f44b2882b0a220c142988b0715ba08d421dc0a101290fae3308df9010e1af43ef875b024a198c34683cd151210ec182896507d62dca21dc6c10f761e3c35e87df0eb6049421d8f6095130ef41a5800b12af3ebc1da468d8d7a1f7c36d86bb0fba1a94092868d12ae0c144aec131000201321f5c3eb1efd255e3308df90d821eec3c786bd0fbe1d6c0928f611ede19f4288852b165208d47bd8ff507ce10fc51e4509824a1984331823b0bb217746fc85df0aea3fd47648a89162e2c6458383cf060a021c4b289570d760eac3ee895d0eca14242244a89824a198433180870d7a1f7c3ad8f93079e2d9c59683e707fe0c1454487ff2003026c04a4f93810e1aec3ee86a5009a000c7234ec9800a00247648b1716320f3c7c980869feb198c033820704bf097c04a4f93824a1aec35e87dd0fbe1a943b286db009611247aa812b01ca14a456e8141014205d2764c00b1c8d2dc609286610122024c20b8b7116aa37e42168b4f0446021c35d86bd0fba1f7c358875b1ece00147c98ec916413e4e331821f040e2a0410683ff00e53d9e1f583e716420ffc10f8a8096e3105c09286610cc610b404386bd0d821f7c3dd875b0f1e37e47b38b5d16e210ec18283eb12ca3dfe33e8b628877199c33086651ede19f4288843b07ce284477f821f08213dbe5b18b2b07ce087c1ff8a8696e304942168417010e2d7436087bb0f1e3dbc7b383cd077a1afc3e786fb0696002c5b8848b076e15d40df4b71882e14545b84b5d8d7a1f7c38286db1c963d847c48b5c9edf105c58b852f16353d9e3308df90d821eec3c786bd0fbe1d6c20b81250d1a2d747b3852f8cfa14bc2884f67882e024c04881251ecd2d7635e87df0eb61b6c20b808d012204947258f6107ce0c141fd83fd07fe04b45ae8a8b0282010403f4f679f262d8c1f58b2a8a2b19f428a468d8d761f743528fde861b199c29f81250cc2198c5bb8aef1ec214c47bf4125861a04947b78e7902490c3618681250e62088a092c30d16a20c347b38223083a1a3409286611fea149c245830d1fff29145598b53015603dc7fec0871d2e03327b3c125061a3fd47fd86611e1e3d9c6fc8419169d3c3e33282471e1d3d9e092830d148a2acc5a980f7079a3d9a7fdc6610a4e199c332823b1bf23f642ee8063075639e4540841116ae2d3c1ff83cf10313f6e3328fda9ff319847fbc06907f13fd621581249fe708dc04a4ff1950a087c5934fef965e087c5454fed8cca10747ed8e4a9dcb02a455047d980d219841fc835507ee199411b809501363742186ce7d024a3b9420b830d148a2adc5b080f70fb23f445b4841d16bd1f6655b8fc916210c363ec8ee5060a0f8c1864feb84763f627f4c04f1dea05aa772c7d9024a198404386bf0f9e1b447f4896f148a10ac55b85270156122c77280cc9fd3021c35f87cf0da20494330842b0a4e122c7f28feb162a3fa415e8a45156d3fae1228feb1e21) (ReplayFast.packedGroup 6 0x8d4103825b01291a5633486670d29201e0028f8e8883001409d8661100e209c79b8ae9164e168c2204827800a201c0498091087e1984331895d15a1201e0498091087e1984331842b12ca201c71f813f003a209c6fc85751e6e001420b813b075225a404386bb0d861f743c886a50f7a28242d187d916ce19f42f085ce94132af45528b79005203a41e7804a92d319942f78b2f16562cb433e85e1079e28224b2c43f012602443308663100e257671f813f003a02941058df9082e001409d895d010e1afc3e786d112c6168c5888ab70a122a7a4b1cabd154a142458d495d882e20ae0228b07155a0abc0438e971df5201e20b80930122001409d86610cc62b646fc8f13159e3cd410f8207158229cc106808700560ffc75f80728d1b168c5564509855e3be221fc0050cd2199c11d843f15960194734842d0d1910fe11d80050cd2199c2168807085a10fc11d800512ae20ac4ae8fd90a1120ae11d882b0bb1257611d842d0bb217742ba843f000a185c3058ff51ed60b6c71f8f831585255e33386610cca0194031806914e6104440e8ace905709847f948278c2e182c0e881d905a910fe11d80050cd2199c216843f100f2b4434ac0651cd21a3634a8094887f10b47e8823b085a17742ba843f03e600143308df90d1a01945618acf08323e0a346c661085a37e411d85d90bba15d47f580950a12028404386bb0fba1d944038b110d1a2d9a403c5df000a04ec1ef8dd3088a0f3c5ba853115d91d6e01480e9009110fe00286690cce10fc79b8ac500ca39a42168ff30d2b026c0508160861b0014330866315962c84032830c887f08ec21685dd0bb215d47fa8eff164e2c1c59683e788321a32186ce43027d04961698f6a800b0c3400286950e6200163ad843f07ce105c002830d024a198430b860b0cc62d447ed8305162637e45af841f1fce3b3415782db121110fe21f875a8fb319847be475b87ce00143308b6f084211066fc8b5e887f0f9c18683e916423bfc1ec841f1f9e2caa1f4c4171ef10f9e18683e70d2a1cc41f3c00507ce021c35e87df0db60fa45a88005024a0c14772813087d33cdc59343e7800a0fa421f80870d761af435f87dd0fbe1f3c35287130db61bec1f38b51024a1984331830512c239f42208eef1635110609283050262000405286630cc225947208e2f00920a743ad80e501b63ea21f3c00516a210fc04386bf0f9e1b4418681250cca110458d8b1507ce2c5a220c005087e0fa4186812508811d6e2df8252888319843328b270be62dbc22085751d8e0faa220c067010e1aec3ee87130cc6391c0bd8fe2887f001421f80870d761f74389842d07d22c4c0c08faf1f7510fe1f480050cc62c9c033824111210fa6002830d166d0f9e33e85f10cc228ec309860b147a16e42c48a36800b0c343328005082e107420c8e4b1fda3c3c2fb841d0832392c2848417024a198430b860b0cc617641208eff1bf229145a78b1105b62adc004c305055e2422002c30d00121a541868665001217cc09286610cc60fa44ab80051e6e257404386bf0f9e1b441f385e7087e258c41383051056149a1f3c009000a3cdc092830d0cca17cc1f4895d010e1af43ef875b0e0a1b6c35d87dd0d4a048c33086630881001600483e9061a19942f981250cc600141118b0d12ba179c54480670aea38ec723826f841a09ba002c0870d761f7438983e9100e1f640338009010e1aec3ee86a507d2392c002804d079a2dca002c0870d7a1f7c3ad86db024a00940028001004e0f9c0958e3d15160fec0a0820d01091f6600480870d7e1f3c36886bd0fbe1d6c38286db0cc204941f48df912ae1f642938b151fca3f5c24f848b057a3e924aec66104462c842f38df912b9255e330812500120c3433285f307d237e404980910cc6255c1118b4f0bce28e471d85a3041a081c59049578856024c04886630fb2224610387ed841a38f23ecc0870d7a1f7c3ad87050db61aec3ee86a5061a199400485f3024a048c3308663104e10fc220ce4b165e3d147c4889112c610f41f3443f8cc2179c33e8a3c87d30c3433280090be604943308b33167e1f646fc80670fda2cd40438b090d7e1f3c368896908822cec33e83e9087d11063308527093e122c59c443f810e1b0c3c887bd0d821eec3c786bd0fbe1d6c35d87dd0d4a049433e85110b9e110421f895692d30c3403387ed161204943308663012610ac1058b3b02f619f472383e9947616e451e400980120c342168f0e80130c34004842d1fb50026594842d061a04943308009161a37e47bc8b4f1642021c0c086bd1f5e1f7c2ee85d50db61d6c047808b0bbe38ec1068211041e2a0457c803f010201f41fd814107d207d40964009861a19942fb80870d7a1f7c3ad86db0d761f74352842d024a198433185d5146a0c14448813112c60024003843d1f5e0f9c4b44a35965210b42ec8241146a0f3c5964b29861a19942168f791fa22c7458481811f5e2a862fb85d49513179c1f54a35810e1aec3ee8713160e3f547c9495d969e168c51c4891824a25723ecc6610cc63ce459f896112ca16ec4b143eb8cc228f451c85c514690c361f58f37046e0c3420b8a891f3a3d7c7188891044610843ec48919c62049433086631122209a3ecc66116d62d7c3ec85229513105c20e84191fa2392a186c3eb046e198c1a2830d07d6)) (q (ReplayFast.packedGroup 6 0x1fc434a82db1d5217bc3fb8b6716222da45af87d90bc215dc33e8a468fef19942f7866708221fdc40388010ffe0abc1f58b130bc22c62400c801127a17142dc8940900f2c6c157866116de3fbc7d083ff124d1fc600287f114c51a5600480670cc608d41058fd9003a087c33486670c2e182c0f282d301b6043c0af8a750d2a21ca3f8c00514d610843f848018cc224bc49c83df12511ff6004842d046a3fd42ec47f78cca199c20886610cc63e8c55c8a7107fe25645088335124d1fc60028a6514ae293401883ff0eb73cfc0394009800a185c305875b05b600247c787f10fee29845a78b0d04462acc2d18801015619844988f9b0856149c2458e4f01a51fde30b860b05b6198433183050fee2c4455b8b69030202ac157890d121619f42e28b63038610ac29386ff09161e4436a80d28fef185c30582db0ffa1fdc157896f15791ffe2688fa3055e2c5a3fec3050cc2198c484890b07c6134434685a316362ddc2158fd28fef25bc58d47f180123e3c30b860b0eb60b6c002866114b62c845838aad165e02ac15787f10856149c24580d30da61eec37e81e115e61fd60be81bc8fe319845958f990cfa24d2004c6170c161d6c16d80050cce199411d800902762b2c5678a5315862a9c568809f055e10b404a80630fea255a004c23b0eb6199c33086650fee10b42ee80091fb2149c03183ab08221fc45a78b5116ae2a045a983ff079620623f8c663060a1fea004c23b0c2e182c16d86670cc21994004809f012a018c20887f1169e3e6c5a8881d15011fc63308663060a1fc43ff88030ffa3e8c1ef82af1621200615281e516811fe655582a11561002630b860b05b60014330866314b229445308dc700111fde11d86170c160b6c00286670cc2199452d8b21164a2c1c556809f055e10b404a80630ff21fdc3fac41107be1fd23adc6670eb620047c7881f013e2914403875b10023e3c522882b169e3e6c11185a316aa2b9433386610a7e2d442988a32905729147c7830512ca25bc41587d892cb29147d0882596ee199c412496384b20252412c53f104a2dba4b0cb1b05422d2a257c4af025120ae33e8966904b1984331830515fa257c2988aee903f0014330866314c2298c53583050b4625845228dc690031d6c002823b1002028421685dd012a2914007881f104a294a40fc0a1021e207c1d58060904b001433086631b8e2dc4530481f821e185c30580e103ca0b4a403c10f1f8d200611d80050cce1994400813b159e294c5688abf013e10b404a8a4500c6255c29f8ad508220f7c298881e900308ec3ad842d0bba29142ba8801162e2d8c5b581810832391a400c667148a14fc11d80050cc6201c6e38f9b09a2027c1828b5f15ce200404a48078cce291429f823b000a1984403830514c22d44572809f0a62209404a48078476001433086630ffe257c04a809f14ce14ac532475b948a001452d8ac5164a2c8459584d10c2e182c0f281248d2b0a740028f6b1b8e079428484d1162e0a845a4450996220a845a243f783ee001c0c081311622134458b425b9d1e175a002c0051e2a198c1a280058cc2096c00283f6888310bc7ed443f882e3f42002c25b000a1dc456586610cc6019409f8a9d01d23b5435287dd0d9a1aec0528087019a105c20f848b0a4e2d5212dc6611bf210fc2208f37100e096c71f8509156e2a7c01480e91cca021c20b8fed16bd142621f84411e6e201c71f850912ba021a284c00502763cdc34686bb0fba1a9428485a30eb62a5a284c6bb0fba1a943ad8aa4888310fc34a8e3f088210fc12d8695105614244aec4211c91142647d86610cc6019409f80a51c7e021c35f87cf0da21fb45578a990a122c22415c6610cc6019409f80a51c7e20ac4b14695800a2b645678421010e1aec3ee86a5000a2a3c76a810315a51a363468abc887f096c2168fdb04b610b434a80651c7e1984331813f014a10fc293848b12ca2aac54a8b1101d2033436987bb0d8225740434965885a096c3328aa1085a198421f85270916096c34a80651c7e198c09f8f21048202942ba8fcd1c5e060437f8faf0f221b544ae8ab7055e034a4aec6170c160b6c002813b07c63daa21fc25b085a1a5471f843f1eb62aac54a8b1701d23c2c746443f84b610b434a80651c7e1984331813f1e42090400f8fcd12ca257421f49658c1618547ba495d830215d47d78e2f083e1bfc55d8aa30f220abc0748ea28d2b00143308ac30d2a149c24f8aa71f962b4a34ac0051ef22b140c08ac715aa3a947df4441962210fe55b8a9f055e03a472c43f9805203a4746430d8bee175a12dc0050276198421f825b04460c342d183f79bf22d3a186c25b061a08d4590425b887e199c33086650882096c79b82370d2a201c03483f707f225c47f9425b8cc237e421f8441000a04ec33086170c16198c12d80651c7e04fc34a82db014a08d44ae85270916258c4b285a316222adc54f8181055e03a406786d30f761bf40e1857716cd25964158b2492c72af45978b1b055e393c4b1495d846a19843318065027e029471f8005027625744158eff0fb22c4455b8a9f030219f415780e9121a032c0fa86d3113e1eec12b86fd128216e40e1482b8cc2198c032813f014a38fc002813b0842168c415495d8cc2198c032813f014a38fc5bb89631c623a72413c6c1010d096e331880700ce) (ReplayFast.packedGroup 6 0x2c345aa841f061a2d0430584d10c0a19845a9865b16ae194c4e2430d800a29840f18af902fa19945a88e470aea14bc120830c8a5f2ccc57c8b21041e09bc71d421f824a00245a7821f04462ccc309860b0cca17c42c48ed316ad087e297821e8fe309042ee47ed9d7a2a02297c42f0cce1984297426f8bd62d5a10fcae516aa1344333866116a214fc3f841258012001410f812504de298c59a8b6916be10742f380870d761afc3ee87cf0eca1b4428380e5021e045455b85091e59141e04e817302f23aec29487ec895f0b4c28385e7095e2c4a283c66312a227bc19a8920895f3c5c2f385bb168e0a84492426f8012087c09286650be609bc28386130c1616245b68e9884df198c59f8b1b16de106404386bb0d7a1afc3ee87df0f9e1d9436d87050df612bc03387fd12c238cc13781bc8ffb0014535809d022a05cc0bc8b791d7614a42f587ed80c20ef422444af800a29ac04e8b2f1e8a06040fb820d04222a2c75e8141095d1bc649d85c51279141e33285f30c26182c5848b370b122cf42bb85e10cf2291a0aec0050cc6296c53283050b4625b2092c009043e199c3308125166a05742838b630a5e105c3f6450795ce2da433086631c6219f404389c712aa1aec09387dd0dce05a42968b6082bb2da43328663164a0c144a789550b7617cc4a841258012087c0ae8507024a199c33086f1084214bc3f6c0670cc6024c44846f18cce198429780670cc6024c7748207041a38d2092c21f0de2049458d87ed162d049609287ed08422dac3fbc5e71c7104965bb8e3109a2021c0928f6b0d7e0a743e786fb03c606f40be8b048de300143308a6b1b8e1bc453445078cce198459f87ed0a0e2cea3f6c66109a21bc234ac42b01290576333815d0cc2141e215852e87ef1a0c44542bd800a198c5358a5b0b460c144a7415d8012087c3fe815d057a1ffc34a8b16843f002433486650cc6087c0338241040e082c0c4823307ee0264218c42d01290fde10f86630482019c103820d00120fdc59a83e91c790fde004821f0cca19a403382410cc6081c1058189046605ec106800507d20fdc2178095012e38f452e43f78cce198429f83f716262b743fb8b1687ef200435f87cf0df619940df85750619087e00480050cd2198430b860b0cca198c10f8a6316222c940c083050a0e10c41fb842f0a46207c11681e305a6142448343f7860a2d8c1fb87df0d7a2d7c3ecc41b010d0fde0028a63013a1b6c38283f7041a3af40a0881d153d10c65928b35000a298c33486670cca198c1178a83042207dc38287df0d7a021c5af8411114a10c420188a307aa2d6a283cb25060a199c33087d90cc2198c4a489550cce2d8c283853d12950fae52282da82bb19a433386650cc608bc0ae83eb060a1fb440384d11f0a2a1a403c6610cc625223f6c6610cc62b8453e8b3b028a134443c43eb8cc229ec56f8b2b028a134443e42bd800a19843318a5b1b8e0c144a4421f8012198410f82bd16262c1c5848419060a0fac403842f0a4620643f6881e90332c245838b130cd2199c3328663045e104453c83ff04222292403c82b162d0fae15e8b07060a199c3308663129213443ec8b16857b002410f86690cc219941f58807085e148c15e8819060a060440f820d045a07dc0f187050e161f7c3c886c30e8e3dcc5a3887785423da240fc03900c6027433386651d7a02040b68ee708151ce63e782a10e710af621786610a4e122c29185290a0219a433386650cc608bc2088819060a0af459b8a85042222a445383df11490af620c881f057a3b2c538481f88320c1404e866307fe021c15e88a50d76084410987dd155e2bd43b2810f0076110c1de806090332c9c20c8fb2900f201c40c8305030220ac5b58419103d20ae403803900c6027433486670cca1344092811503c601841168081104b0f54205481f813a021c35e87df0db61c140fb820d1d7a0504551881d815204a240cc03900c602743348665163a2cac593841f09a2021c09286bb022a078c3ee8061045a1d941de8081165a0fec2f58444900f19a433386610cca198c1178411100e0c1440e8819166e2dac10884d1114d20763348665045e19843318a7d150e13444538a7703c6049630b860b02492066330866307fe22944ac821109a22cea403c6690cca08bc33086170c16198c58e8a7b16562c9c26883ff118225645088a77066a078c169892687d7002410f86670cc20fac3ec87ff8ffa0c140c088010d7a1f7c38281f7041a1ffa400cf731ea22daa3ffc0970cd2199c0ad8ebc8ffb199c29f866115be2cac59387f789a21fc629889ba87d719a433386610cca10440ae87d90cc2198c3f8830507d613444a447f18cce14fc53d8adf16562c9c1ff85311319087e0028a5914ca296c52e8419060a060404386bd0fbe1b6c38281f7041a08441078a4d14ae018c01f821f0132293c03e80a9028204a210fc3050cce198410f87d9885e14ba34ac4d115fa20921f5c663150e2bac5b5814507fe21da10fc6670a7e001433086631b8e29a45328a550a62257a004c6670cca0024033821f046a1ff41f58acb159e2b0c56c8a731fb23aa45688ad508222b5c1ff867d0aee285a1f5c7fd0012019c11a86650d2a088c7ec8ea91f362d442f78b570bc20faa34ac7fd0cc600240338235040e083410f8f3503e6185c30586651fb2)))) (q (q (ReplayFast.packedGroup 6 0xb5409d8f6b07c604f479b81d70b2e389c09186170c1638fc16a813b014a0b9c0ae8ae315b6096c548415d82ba38f4151881d1eb10b9e5988af51532096e15182e6827b002430b860b1c7e0f8416a80f10a0e04f41f2415d8cc638f404389070d7e07d43e78a970da2096a09ece3f024604ec0ae826f1ed60f8c09e80650cd2199c30286610c2e184c33286631cd204fc00e80a502c20a5404b807b11f606e42b5838500c2039438d87e115590f8600480f107c2001453181dd1622078c57d817d169e38fc55b82af037a1bdc3ee87130c2e182c16d8b35024604ec3318907049607d410688fb16490f8671f86690c0a185c305850703ba078c16d83e1022a0a64302860b0cae0c0232cc7cf0fbe1bd437d87150a5f068c0df858b049d0f861f28b0d16662d5c57c8e2702fa048c09d80a5153a00d42978e47037e0f8433d452f8aee088c216852f16a10f9671f86170c160b6c091813b1ed60f8c1f2859700ca1984331813f014a196456e8adb15220abc0be8035037a19ee00686970dfd196673481411c7e19640438e3d0d7608343ee88fb0dce05940738a93041e2a5a32ccb0915322bd47a7817d1cbe096a2cbce3f155e2aa471e820d041e23ec55645078a0e142673481411d0a001452e8a4d149e00bc284806f0d661f7c35e8f7314c91426002820d042223ec52d45079c7e00145288a55149e029c07380051c7e29443308e690282059437586ed0f9e1eec36886c1019a021c2458417083e149c53444af9ee614dc73886ba84b7029c07380ca81e3002409180f10b2e076c0788f37000a298c52d81250b4629aa078c0091c7e048c03280050cd2181433086170c16198c16d80f11d0a04fc00e850904b61dc45308b0d15022a7459081e503c23c7c5a0829515f23ca4152865884b701943308663027e007428480a501423a14091813b1c7e096c257826f0cce199420885070fda2d1455b80eb153d1966143889a84b7079412d45098cc63c9a283c6670cca10443f68b69156e2d7c065841d1d3912be0328441847610c2186c5071ed509be25787f884b73dac00286670cca29645318a51055e0f7c208891081e30024091800501e21dc45308b4f161a07940f08b4115f22d5c152817d04de23ec11a825d04b6088c78d830c84df2c345908e410dfe1e443618f7316a103c600480650cc609bc078415d88823daa078c00902ba079433d81e10012048c71f86170c160b6c09d80f1168a2bec55b8509153e029c17340f18d1a25743ff86590b4603c4577413d80ca19a433386610cc604f23f6cf6b0d1a0f7c3f689108fff1a344ae88010b462a9405387fe90032c1c5978b2d055e15dc77147ff8d1a257404386bf0f9e1b4406587ed855e2c1c2d18b1a8cf700240ae823b03ca078412d825d11f600240918e3f0c2e182c16d813b0cc61fb459285090cf51fb67b58e3f024604ec1f186590fc212bc74a84af152a2c2c5788f3b05cd1f863318aab15620a8433dc90703ea227232cc6130c0a19942b6860b0cb22c1c5568af3165a0abc0be8e471246163448d444187be110425789108a0f0f7c48844af85460abc585444195562ac4150891082bb048c09d8e3f00ca00143318a5914c62944157815d14d6168c52d826f846a2364105415d800a198c11d8a650832021c35f87cf0df605740e1817b0302082c52d415d84763eda004c0050cd219940048f3702ba2b2c5298ac51f1e09141378ac703ae3c44560822d15aa083c33d88be84df0574004800503b6294a0aec0091e6e001433486610cca05745308b4f164209bc59981d715f208b410788b309a22d54220850684df0014257415d80123cdc33486170c16199413787e1060a05740ee81d7045a20043f68441148a0b544b787fe9003198c59a880715f51fb618288010fda206240ec20f15ed20663318b03100f083c450480196761fb6268880682bb1f84182826f00123cdc330866302ba1fb44a447ff8cc62d2c55e82a3120d1ff616080da8fdb00142208dc682bb001452e8a630cca29ac2f9815c8fc3002479b80050cd2181430b860b14b607740eb8659163e2bcc1498a97050e3ae4478453180420e7a283c2230b46088c79b8b211666001453086690cca075c2f88b5715f208b42f1820f11a10af60eb822c84df0024002826f0a0e00240ed8f370579141e0928008895f076c530426f83b6298a10fcf0103f904962168fd08013185c3058665001204945658acf158e087c568841904de2b642f984af15b22b0c0028a5303c62b0456b83eb82fa0c362bb8e4684df2b1c5688f7315a210640028a530d761afc3ee87cf0eca1bec137811515ae17ac283426f95862b2c30b860b05a62b2415087f31d5e39041208ac4843f04945678009158e09bc565813b0c2e182c10f83e307d63daa10fce39043e2b42137c009024a2b1c56a8ea5010e1aec3ee876515aa2afc567813b0cce1984568853f0a6226ec1ef8dd3043f17ac56b4125801200140928a61169e2c34599821f04de088c78d8b510bce3dcc18686bb0d7e2d043ee87cf0eca1b4428380e5021e2acc32dc2a51e590c360028a6103c62be40be87e11c8d09be599830d0cc210bc291852916a210640028a61013a3dcc35d87dd0eca09bc2838e3b088e05b410683ff0fd914be0be84191ee6391c35d85750fba17542ee87130bbe09047c3824e861b) (q (ReplayFast.packedGroup 6 0x33640dc85b1070a102a360c18103c6336410781f90e0a1f7c24f86bd1a1a1f6468446b3860a09be1378128801734ec67283050016346435f8c29042205140fd870b0f221ae437086b28d7f0c1404b86bf1a7e1b041068ebd02820f740b2810b1a910f7637686e90f761f7c38486db07b91b061828df303f51afe0f18d2902fe083c34bcdf303f91a3674f87048017043c06d801d002e004405280af18e6002c6148665842200bc0a3833d9e3a07ea005c10f013a01846ef83bd013a2c3c0a0815302521b7436f87cf0f761d5c38481fd03f6002c001817f041a34a404081e307f60a540dc855d070a0ddc6a2414d829a0cf46a18d6b1ab632e43328d028ccf366c2f58d948ccb02ac332860b1af519961528e410dfa1eec36980cb01d631f2305c18103c634bc6cd820f03f21c143ef8d950e2a17ac127433d867a33e469e8d510cce32b22e1c7050fbe1d1c7b4433d867a19943468cf1194a30ac15784351a56078c6a9860b0b8510d60be8215006206f437f86f70f221f7436186b90e26021c039824f086a3582346c1810d1a3234607830503fa1c1c38287cf0fbe1bd437d87150d2e1482359c06f000204a234bc2110302078c64c80311c5e093c0d1858b19911a3615781810cce19ee60e82111d81199e15783e28ccb34ec6728c9d18520c14055821103f61c2c3c886e1025218160a38c72867b0fa419e8cf1194a18142e1460b81f2358a302cc7501da358a2e4c5eb1ac1170e15785070d9a1b4c3ee87bb0e661bf42858d530b2f0bac6b186531ac9164612985911ac9142e0f187f51a550cf619e8c8d055e142c0c08e410df61f3c38381f9041e33640f18cff01d6319a285c2af0a1514ce04b86eb0e0e05940fc8141041a3af2285ce410dfe1e4436a80cb014e319a19ec181060a07f438387050e161f3c3ef87910df61c5437083051c820abc19e850a8a4304ec720450b812e3af41068cc9049e14262f58cc28a0f0abc79643e999ca32740558d3b060a0fa40a081290dbe1eec38481fd02fe34a40f1813b1e810fa604b8ebd087e083438287df0e2a0f9612783e19a9a096e2f58d46829b05346a18d031ab62f3465c825b18fa02ac0c080291daa1a943ee868b0d9a3acc00680cd082e0d2c245830d861a0eec35285750fba3ada186c049009e00b41de8f651b19096e07b8d96829b096c1868d3d1a762f046728c9d060a02ac1f081310252133c0a68d1901de0f946a583e90e0e1c143e787df0da21ba47c8852102d50fa60fe80031a8e01246a686a90bd61f3c38b825287cb351c2998e6d0fb105360a0806b02c6026421f87070f9e1aa436883e907ca033422a84d30f0e35246a387e3079a1b8c025802902990fa638287df0d7a1c1c3e786d107d110fe03181fd03f605fc1068ec51a510f8618286dd0dbe1f3c3dd86a90e1207f4001843e861b096c031830d055e32346568b9f194a0c140c081fd0e0e1c1438587cf0fbe1e4435486fb0d7a1ba438a87470dc206fc0438575082e0f842678507198e142464a82530672092c2ef85c3041a083c6658c990bb600fc045807d0a460504778450981320cf40b980e51daa315a19ec141067a04a2283c7d919850f86098833d8152315a186c3e11766323472c80e918cd096e19e830d04b634f469d8bc119ca32746148305004e08440fd87070f9e1aa421fcd491a8e03dc1e6804a87d3021c28583e50199096e157825b19190c36186833d07c234f469d8bc1193a30a4182821103f61c1c3e786d11e5a0f9607b8d4887c30f841f1c305030207f4733870687c30b9c652433d9a8635ac6ad8bcd186e0604013821103f21c1c38287cf0fbe1aa435e8715009a021c12784371b290c366728cf9183a33c41088edc84df09bc0fe42e79786396407b8d62857b148c292846509d509be79286de84b70abc6568b9f194a303c1828181004e08440fe87070e0a1f3c3ef86a90d7a1c540268087049e10dc66142238f221d320aec0f51cb104fe1528e58827b0c14720833d0df61f3c3a4413b827632741518d3e82770abc1508cb4824b39e400440f18fba1b62004c0050cd2185c30586650cc600240918e3f01e20f8416a813b024a298c55b8f57120e04f479b8b2503ea0af444e413d824a03c459a83e11622185c30580091c7e0b5455b8f57124a198c4838123027604f459288fb041a38f42e483e916d104f672081f51c51049600481230276057409e8f371642168c0928222827b002409e8e8502ba2a047348a9d005e048c3b880f116660f845a086610cc6019409f801d0282185c3058e3f05aa184c3328b0d054a096c590820b0482088c2f8858916ae178c378894084b739041088ed682bb04f40048e850246185c3058e3f07c20b5409d80f10cd219942848f6b07c60f7c12d8f37045e09bc0ae81d714ee22741518af7153629fc01a875a82bb002471f80f107c204f474281230c2e182c16a813b1ed60f8c1ef825b04de199c3328b3105460572137cf37155e2a345388aad005e08443ad425b8012048c30b860b1c7e0f8416a813b027a3a14333866504de0576208830c827b002409186170c1638fc1f082d5027603c4283813d16822ccc0ae8b0d1e6e075c5908af90b46083c111843f1c79057609187710276198433182a5122e241c1f18e3d041a07d447d8b20827b002407883e10a0e048c30b860b1c7e) (ReplayFast.packedGroup 6 0x9446a3400b829a002c6a18d6b1ab606040ac8787186d05660ac8d211a06164c5e686f718f9164e6b581591a42340c6ad81810cba03940898c7d0286059429986ed0f9e1eec37d87191c5e094c6cb8d7b00be366c32f85930ca6260a32ec15918fa348442d80ff1b2d05666ad81811a0635ac63e8159186e084401781471e45056663e8d6b02b22f3432e80e51daa1aa43e787170cce094a32ecc7d1a0605645e68d6b0132356c06d801d002220640a0815502a6197434bc1031b2d19760148063015206045a68ed50d4a1a9c3ee87df0e061b240fc80c1041a083c14180811a5e0ce63ff81b882b3356c6b5810f1032054c01c8099021e018437180af003a31f45a6860b1af60a540ac81051b2d05663058d7b007202640318b4d0a1e083410780811a5e06e42d883850ad6183432e883910820b84436400b829a002c0ac833919f234f46a88c2f060a06040fe87070e161f3c3c886fb0dc21bfc34b8d69100e0cf608880da86730ce419e8ce5183a33c440ec2110a1f0604378433d867a143c5e18c2b1a361c3e01381450d7b1c3c7998048867b34ec5e08d1918520c140a2802704220cf219cc3390d791c1619d868104a51af65e18c75099a2f0c76a86a90f9e1c5c2f4c2530bd2359219cc33918ce33945d98c1d0052060410881f90e0e1f3c3548ed501ca036c00f881c86730c1419c818103fa1c1c3e786bd01b60394088882a8d7b0c140c081fd0e0a1f7c35e87070f9e1bec354801f014a1acc33280871c5e105c2ba887700523db243bc575082e2ff40138f6c8ccb2e340a38b80867330a43328c7282b305340ac8cf91a7a3544182818103fa1c1c38587cf0f221bec37086ff1ad20ce4403cd1d18ee2006054814302510ce608880db014a201a0acc00b029a05646788bc306721d1e68d86f718e91d1629b83cd1fd11c3e0848d628def03ec0a18f331da90ce669d833901ca04446a98c7505423b5435286a90fba1f3c35d86f70e2e021c0e08253082e15d42e086d98bbe17546b343399a760ce440c44cd8206358a19cc0db18ea0504052801f01c201ac6b1810306720a8441f433980523b5435286a70d521aac3ee87df0f9e1eec35d86d90dee1b2438b8785010e04a4060824b04a60ce40be82a904321c9421cc7c10e1d0ce620b848b037e15d41da86890d0a358c1de84cc82b3002c0a6880102b20ce421c850f83020c140fe87050fbe1c543a3830510ed0ce60728bc119ca3464182887903fa001c00180490d4a1aa43ee87cf0d761b643a286eb010e04c419c816b082e133c28785290a46352a43cc7050fbe1c543a3887784a61a0419c415990ee056421ccbb319a6319c07d8ed50d4a1aa43ee87cf0d761bac38b808702d6094c21c8d0882b305640c0830503fa1c143ef86bd0e0e1f3c37d86a90d2602a43598143177a00a40438e2f001a013420b857506960ef41da415983020c140fe87050fbe1c5435e87070f9e1bec0438e2f04a6105c2ba85df0b8232142ed808b02b2036a43bcbc119ca3464182887398e603ec0a1881f87ba0592400c00b029a20040c0881f01ca044441587cf0e0e07f41828bb31087319c67f8ed51ca61bfa415c6a90df61bfc5e48ed518f1207e070881902aa02640bc849f0a75207638387050f9e1f7c35486fb0d7a01347178087077a15d420b83b4903302640b9480781323a0435948018132002c0a68bc119ca0c1440080e518e600a405480490d4a1f7436c87030252050421f4801860a026406d80a518e600a43fc81728fff16c433a47f9828204a436e87cf0d5201243fac1031a9105d604c806300fe01f40ba87d98b6608a46de4159814a0044182806303fa1acc38281410fbe01f438a8fe0801705340058cf902b234f2371c10f01b51a5e0528129028e31da0accd5103020c140fe87050fbe1d1c35e815910ee35a20acc1131ae2021c20d8d75093e0382005c14d00161a5c67887d91a361b8c61581450fda354c150887302af056433981568fdb30ac63a802f1a3633c40a28ea1042a078c69546e39a3633c43718d5305421fb4072805f18ea243c0a181650dd61bb43e787bb0df61c646b281c10b26094a3f6c83f0fc3042c6b146e38072044c0f18d2b02fa359404b806100c62c8c63a80350dc6083475e808109fe056c19783010cae03823eccb23021e038406d80af18ea1f646a982a11aca12846b1865d020a194c42147d9813a2c8c0f181730d820cbc14c46e384961c5c3e786f5034615841ea8d5e8d830c0432bc63f0cad196638386590e091a5e0c086c10dc61a5c60e878784221bc234bc181060a07f434b87070f9e1bec6f98e4104221dc61508c308eaf1d5c0a2814317f91a5e0c086970422083c3adc1e3184d1a5e18286968eaf30940a38c6e8dc706043718cd30e9a33fc1508e410df61f3c299810b1a151d360c081e319b2083c378cdf303f11b8e0c0830503fa1c1c3e786fb0dc61acc05280a90de231e437fc2a11c811bc608980da8dc7025c0a08ebd041a37ca36fcd270da717ac69146c18302027408780db014a1b043698c1d18ce084401786db83f21c2c3c886b91d0201ba369c1810d661b460a08dde8d8708441078c268d83043c06d8011015e029400b801d01c206046ef814102aa054c3598acd021e027403081810d8233fc14a82a11c821bec3e7870703f20274106820f0102))) (q (q (ReplayFast.packedGroup 6 0x2c21a8d3f18e60bac694817501ca00fc054809900c6096c5e0802900921a9c7288d490b22055403f84f702ed1646072809916222c3c2c8814102a6030c23b8d45045619d21acc35906ae187a115c03f045610240404591807e02645888b0f00fa08ac32e425b81ca0a740878c9d1e5a37ac2c9882682eb10d469f8c7305d634a46a6825b02ea04146a44175961e00fc588817502aa054c04c8675007e08ac04085ad10d510d614e82bf193a31cc16c8bc101d200a40a6c0491caa3cb2043c0871782053469f843518e634a401f8d3f01322c4458780a90052040402486a70d5a394434c85910282054c0aa80c31a9211dc6a2824b041a020420486748b87179c20e84448b2300fc04c8b11161e170a21ac2eb18e505360438bc1001605346398d29007e0b7404c8b11161e0ccc2c88111193a10d40a085c380fa01fc3ec81768b230b7404c833302e605040a98435193a142e78280af06460d0a21ac029015203a402486a50d4e3a4472880cb019a0304133863b05120acc395871e829b00ac107817f03f21c1c77980490fea31ca043c00b16222c3c63982d91a7e05340a9815505d634a419c808719390f8e1818342867300e4371801d015e0a5419b822b0ce90cde04c833901010bae107803505cd0536783820d02990b9e0bf828703f2068437a870685b3078c6948d4d041e05fc12d81699db207e2005c00900160a7419b816907c508660a385c882d3086419b800900160a7417382d9086a354c6158d1b19e20514175814503821bf473a86ed0e2605a4344825285d71f840b286eb0dde1cd434c82ea886b30ac68d8cf1028a1fb45e180270d790b9e004800b066e0b6410c8c2b05ce0a7421a8d5b18562f0c14e8c75004e142c35286ad1bde1a64382450b899a012221ac4351a56078c6a98d651ac2170c63a4435806205f410a81bd0df23b44368806e85cf0b44652829d05ce078c21a8d2a85b30cdc0c082190012002c14e867b03020b640fe81f9060a084461b4219866e0024005829d07c6142c19b8009001616446788bc304321d1a2e5cd630e8a358210ccd5b053a08640728c751daa1a943568e751bde3ad434c81c10676105c12985750b961b6210ccb23053a002463a860b030a060c0be8d2b007e05d40a084cd005202a40358ed50d4a1a9c35680f11cea394434c812b0382030c22886970e1a086412546978d3615e46b2460b98ea06f472686ad099a3b5463a4591866e142c004800b053a16445e68e411c9a1ab463e86971da9164614e81811c821be47268ead0d5a07f41828bb318ce3b540818d0a85d7164417545c981521aca285c3370012002c14e850b07c735ac67c83e31aa10b663838efd03790b46168861105b1142e19b800900160a743058c750a16354c6b28d610b8717ac12987170e6a170c6b1450b8a1639d46b287130b92094a305c3370012002c14e81811c821be437e8ead0e6e07f40fc820f0c160c146338cd903c633fc68785c31a15182e72086fd0e6e31f43058d7b1b36365c2e1c10507d3194c17543378012002c14e8ce51a8634ec69e8305066e30a410885c303f50cde6728d431a760c14004800b053a0fa45e0833710e6346219bcce5060a1afc0728c7300520cdc0248ef30e911afe63988190052339405483050ff10fa66728d431a760c1469e800900160a741f486bf1a32377c0a08c7301523d023dec41b1ea9145621185148f7718846f047b78cc637fa32bc6210cad1ea63ea87c68eff1f543bf472f8faa1cba3cdc7d50f351a4e3e786928f2b1f3c3d447838f9e1e0a39ac7cf0e691bd63e786f48d971f3c365468b8fba1a2a3a8c7dd0f6d1d0e3a887428e531d4439447118ea21c42372c7510dc91e363ca878c8f031e543c047778f2a1dda3b0c7950ec10d463e083508f671f043d947a58f821e923afc7c10ebd1d663e087588f3b1f043ce469b8fc61a6a3d6c7e30f591e8e3f187a28e9f1d3c3df47ab8e9e1eaa3c9c74f0f251db63a7876c8f231e443de478f8f761e3a3c2c7bb0f091cde3dd87368ddb1eec376468f8fbe1a3a3aac7df0ea91bce3ef86f28c071f3430147538f96180a38cc7c90c051a6e3e1860286a31d4c1a8400d8d360032349c69300191a3e347800c8d171a2c006470b89fa3872381c3271c2d1bfe0338e068407019c10146fb8c423752110c06704410fce03483f2810b018c042408180c602022b6c6230ad90a5e31382968533189c14c43f580d20fd2105c067041508160338204840f019c103420980ce082218fc663063d120e312848289cf198427344e98cc213a2275c66109d5139633084e480ff018c03f407d80c601f2041c063010515ae311856a8ae7188c2b9456f8c4615ba2b8c6230ae112263128488890b189424244878c4a121a14ac62705290a6e313829a8527189c14943258cc60c92190c66306410c76331831c8273019409c46e187b20492366c63d1c191b263138de88d770d6c6f24005800a298a354c00514bd199e0028a60810f002c04380971a7a05341068ebd02da35240728ce50156199c06686cd0fba1c4c1f0c3e104a5199e245848d1a9610ac292465d845219d20a6c09700c6053469e40878072025c0318d3d00c20ef40a6820d01020fec6a68593010e1aec3ee876504b611146a34593882e025412381599a9e10746a3414d9c7a105c04a82471a9e) (ReplayFast.packedGroup 6 0x147c04b8b8d028602a435f86de8a3f142c072851f0db606045c680a902860f8c137451f81ca018c0c081130a3e07e40fe820f0606078c64c8e830e91147e38387091d5a3a6c74586ed1cf61c4c0a180a902ce04ac26785050a52105c04a82470a3e107429b8db08a3f330c6d480cd0916147a389c41718fe10743a38c848dbf022c1a486db853a0afc3a48b9e8da7022c16c86e68a17216c2858b8d01fe2f62285c1e305d631c407f8d34858f0d4c1dd40eb810e060416386df058e03ac043800b0a16022c369818105b21b6c5fe810318811b6e35286b10422009c3a5806f02d201340a3843d18fd1b4e16c86a50da50b660c082d88da73b54024802717f9172610880270b91142e16380eb008a021c28581ef01ca060408886c304222ff460780a900523b54368c6a51d6a3a4473a868b082e0334717834b0d811b0e0c081f90e0e3bcc284450b80160b1c075808703021b445fe850b053a390472686ad1daa1b0c07482bf181d142e163850a8da3084401386da8d872ff40808c308a17002c0bc817309f2057c1958342858f0b1c075850b18de040c69242d99cea3bdc0de82d903f91b06245857507751afe181826e8b870c0c094450b858e03ac19b8d17007e01140438181001631bc0548ed500521a943538e751dee1a2c72881bd1c5e07e40fe854f053a18e410683070a160b3416e81ee8a170c0c0a08e2d00f90b1e075808700160b1c28585c30202040c6c145e5831606e22e1cc79021a3202285c0e5013205cc0a982830a1603a40818cc48a1f3bcc026450b98ae03dc640449986a60ed2163c2c7093112b61e685c2859b030416680c2858f12b401f82dd058e39343568508858f0cdc04c8181037a38bc14e86390a121a943538ef71ca207e40fe820d06060c1c03e83410282091c28580a90052030434580c30552153c163450b990a3ad420e8c7e8a133b540278c81079a31fa256c337030231c476a86a50d5a39d477b8699037a07f4181829d0682091c2f28d38893301140f74337841e182a076c18101da083c63880a91daa00a435286a71cea3bdc3458e51037a38bc0fe854f0182030c31c8307059b0aa4163c4530d361c7a076c1810c1607e463887071de63b52075c0870302002c07586df030203b43c38b8081db03b4163850f0422310c61885eb0faa06040de87cb054a303a163c1810f0e30fa076c1e31e06050436140eb895a021c0758bbd01da347c63781051a4903b60c081e31a2e349c10786d302d103ae00584ad01d62e341758bbf01da2f240828bd881db08a407280ed173e0a0e15f850a81db03b45ec40eb8016021c141850f041a00e404c808107f6039411481e300c20ef407580c70f7e14242f582c7059a3904380876d089614a40bc42cd83c60a7417186e304a61e0438b855d0f2a1682163c039013202041fd8f0702aa08a40f18061077a2d145a18339053a0b341638e41052a1c0419b876d003a062c22280dd0932106c6c2450983c6360463f81051b4d03ae28486bf01d6041466246bf98ae03e4640450998f232d40768d82850707a407281810e2607e40b486bf0e0e1b4401a86f51dfa19640d081bd16ca0a0c14e86c101c236bc0768cc8895b021c0c0800b095a142436fc787184914260c08509170208440fc8f490d722e0433286df17191b0e0c086c302d21b442c887c71885142628487c303c61f3c41882110f9a310c3e387cb0fab39d47e147cb813a06043e547cf821e20743e6cc310ece303a3e5c1bd1c5e0a742bb86e3188a005c3e4c24708611f1e2f58c3e8f87060417586f10422309a36fc02f00dd14260c0820d0de112b60438181095a2ef404b80390dbe05a4106820f1e0e020468b84ff02b619c43e081e31a4a347c02f8d270cbe194c6938d230bee0f2c50344ad810e002c28484ad03dd08a601f809904521c160a9807c895b2e3405480990e0a08341078bbf007e01f4040815507f6216c088816d173e2f643e18bd7000a12b420b841b057a2f6a256ceb5104e1d946f58447088a12b406647c397ae17ac5ee470583023b0c0fc87071d5a3d2477e8715037a093c14e88ff0b822f7c36cc247068d142604c800b010e00e4382820d1e0e02040a981550e26216c08786d90ece14246628cc90ca61f0c2d6865f149514262848cc88db308347838039013202040a981550db2361c6c1805f16862d146c083cb0cea16b450246d98db2361a3e1cab7156a19d23e0c5f710d51efe01c8f0702aa054c5b38b6519920ce416682c7052a0cdc00e818b093603723c0c01d015e0a540dc4767854a1d267208e5d1e591d1e12380948e2700e404c820d01020fec107818103c6045469b817900c214a41de8d330bd6112c3b487671dfa3ab40de8e2f03fa0a742bb83031a72091c1a047058a1e021a36cc5eb1b011b4669b85eb1a651afe64185eb18fd1af63c087528d2f04a416cc29d06060d02043c0871a320b6434b8bc08cf719ec6a346978dee31ca33dc3cd1a9119761a9839c8c1705fc01585c983f23ef402442d9810e0b622c9c2111d42000c3784591806205fc79144359e3207e216ccd1905b231ca1f0c20d02823c1a175c20f02fe1bc216cc14305b234fc07e81650dde1a641f04087810e0baa1f2c29d057e32740748f2c85d730a41088c73028e00bc03786b90d320f9212dc14d02eb0a741a34087810e)) (q (ReplayFast.packedGroup 6 0x18c04b8178887b084c17342d9810e35440768d691a7a33e43b38cad05b2002a1a8c03b18ee34b40a3821485b3043c04e82d9053a390472688ff06a2037400b80ea86a335c419cc41b093e35d216cc09d03021b8c00b81799aee1b6c0758e4681ff00d414380c081d71d346b8408781da03ac0438d5318ea04146b1408781d6002c0438d1b01fe172c5e140ff9a3633c407f8cf11a3605140b286ef0d3217a207fcc2b012e018c63a814302ca1b9c07f8eb4810f03b404381ee82d30d4438c410b848e376a081c42b093e0ee207ec025007e01040248c751a56357c35380a902fa0a1c72886f30d1e03141b681a4810f03ac07e8c2b010e03b46a98cf100160ccc085810f194a040c63a41639cba0702085c0eb01fa358404e8d650bd605cc0bc84f902be19c43e04103805e051c05482a51e5a1b3c36a8e511cb6393406080c3025604a40de81c11aca0a142288309030a15e436f40fd8016021c07680eb19e203f463a80a900c602741998103037a070400181850306042c73d8eab1ca2396c74d80cb194a043c40c81411aca04ac09480c30af20c2422886de8217105c04a82471ace15dc6b24103813a393447f80ff8e86358207ecb23164a354c14e82a5194a043c40c815302aa0ce40f440eb810e06043c380ed01d633fc6878d0b0cbe03fa075c08701da002c07580fd1862040c0858c408207058c3ab8e6f02ca1bac37786e71dfa1a6471782530b82311412382d881fb03ac04380ed001603f408181690212041c6c142cd879a14dc0278ef502cd05ae21583b282d31bdc63f87451901040e5e4810302162f62081c2eb177e00fc0c086f1041a040c0a0807d17ae2f6429b86d302d5040e7378165082e1bac3778efd0d3238bc28f825281fb025c07e80ed81da05a469e8cf91aa230bc0818d1d087a2f1463b86bf059910f66178cf91a3a051410a81e31a59040e6a88cf9185e10f45e28c77059a040c6b942cd85ba051c05480270302012435286a71cea3bdc3458e511c8238bc0fc81fd0c72153c1098307059910f66a88c2f03c63c0c6968141042b084c2c8416981da021c0b4821519e230740c08c67029200bc21e4215842a13343878c2a899b060428580270999142e37b8bfc842b142c6158bc3028a078c10a80311a5508560f18d651a5605f410a806f0d6a1ae437a8efd0d3214ba285c50b0bb619640a285928cb30bac3ad45db970200bc5c6450b830213345c0875b0302083c0fc8659188513360a2843d84223c8a0b4c08701da13346788c1d19a6060410881f90e0e3d2477986b90a162ecc013804d0e9605a421e8d088a17078c7818cd902821642266c08701da002c0758c2b1a36142c5e185db099a31d22edc50b1786176c652811110b5176e01380490d4a053475a829d1ac2107436c8d668a17078c7818d2b028205f410a803100de1ad435c86f51dfa1a640d181bf049e162c6b2408799ca021c69d40ed8016176c0768d3d1aa22f142858d1d0d7e0fe61fc8d708d7f03ec63b43f980c631dc01480490d4a0fe404582d88a1735441418cad18ee03a40148d770132018c285804b0d4a39d436d8e2e8a170f446b943f980921a943a68eb481db176c00580ed17860fe463a443781160d1a1fccd6119e2018c1fc8d1b01f63b5435280f11d6a20043a183031c550fe603180990e860a0c1fc8ca485070264088817302a60a0a076c0ed01321efc2ed800b086e142c5d98c67011603ec35f450b81da026421b87bf00161b0c28546bf8d7e3b523e3c35307311f0e010839a8d871f0c3e487cd01160f3c02786bf85b21a9221bc0eb19a503b63e387bf0bb60b7400583330d861f543e386c301ca1efc16e850b086e00fc076443781ca06043e18437041a01f404084ff0f861afc37b8c808f871bdc63f46c381ca1efc0c085db05ba002c19980eb1766334c19b811119b2319c64686c3007e00a476a80a7041a1a94353807d1dee39440a087c28f8f1efc2ed82dd00160ccc3e387cb0fab2ecc633818101f600a476a83370d4a1a9c66c8e751dee394401f81bd1c5e07e40fe8639041a3bb4135807d0616050439e80c10e5e029c15a47cb8f8e1f2c285443783f205a43838ead1de639ec21b804e81db0cdc076814318e11f3e31086748f9b1bdc64147cb90b61f2607d810919011f1e3df81810bb60b74005833301d62ecc66981730282054c63382830052323407480a7066e3b5435286a71dee39443e1c1fd1dda03023dfc08719c9176e00585db1a7a35c403180970e9a35440c08d770db6391a3a6c417083a1d2604a82471af11b6e2bb87c91af1176e04b80630016176c69d8cf11ac21d0c36d80e5022a346c63a8d63028614dc75a8e6a8db700e404b806300c2078c1de8d651a5617ac36d820d01020fec3a187479d6a3f123a1c417083a02541238d668dbf1d0c30146db82fa093c38b86f507aa357c01b85610345176e2ed874d19c9176e022850a81fb03ac04380fd01ca06040b180390de2083403e8081028213fc0ad86691cde058c20b85db08361afc2a182bd1b591afe0b185370a8627322edcd811b56197c6d380ff8ca627a207ec03900c203ac0b18087030203f447f8f4903f2083403e808109fe056c338882481fb018c075800b0e26216c07f80fd1b05142e07580870a16002a28fc5750bbe17045ef82470bb5142e0c0850b01ca) (ReplayFast.packedGroup 6 0x3bf473d8049009e38bc20b802d004e0ef42ba84991875021e00580310002021c0768063030231f4054802900921a9475a868b082e0d2c04a823b061a367424f84231b3103b60c08305034207f40a087071d5a23f47798efd1cf63d8c024804f1c5e105c01683bd0aea126469840eb8152051c345812b00e2030c2a7845b02d1021e0c080eb19720c140d081fd02821c1c7798f6300923264013808681d704fc72c82af1af602ac07581df1a5d03ae0c0802b0da23d8a043c8fd181d0006018800b000208e40c0808702ea3902043c2390df23ab428581fc806b08e47844033868a0d1c1958034800300c40c0800b0066027c04d80a117662f345de8b8117ae0c140a283dd04de07f4082816700023ab43588e7b086601c2019c031001600cc6818bb303ca319c67f82a103c233647208d0f050e1bf439b82e90ca6342a019c0310016021c07580ed02062f340198bbc82070854081821503c200cc68b40ed80d61d5a075c18101da03ac5e68219171903ae10a810303020c1435981fd014a1c1c77e80eb1f821b8a076c06b0282199407681e51af61d9c6ef8cb881db060418281fd0e0e3bf46ef80eb83ca1482043c0310302021c07580ed179a2ef41828f4d07ba07f45cf81670e123ab42948e8b1cf604b426785051be22f6a076c031001603b409d81e51af6348463e80a903c234bc6ca80ff0d8e39440788eb50dd204ac20d8167099e14a46f88d98827703b465c81e50ece35ea076c1810d6602a40198c6e81d7021c018818101d62f3435980a9171903ae0438031030203ac61b83050d663d340fe80a5181e1c1c3718efd1f8103ae043803100160794075815301da35ec63e87671972043c0f0829b1a5e0a1c41c410383c234ba076c181060a1acc0fe80a90e0e1ce463c4087801600c40c0808701da06040818c37060a07f43838efd03ca1dc47204103828206040318f07041a040a076cbcd17020c1403180ed03f903ae0188181001603ac61b830503fa1c1c74d85071bbe303a075c1811e0e08340fc87071d363bf46ef81e50a4232e432d8d7a810f0504018800b010e04ec5c0825501d504ee11d81810276056461f413b828204ea075c1411e0e2ef40a18b8c810f06040b9800b0476021c0ac813b179a03ac5ef413b84aa3c1a043c00b1b2a2f5c61f8087060a377c08a822705a204ec190890a82b330dc62280eb860a107410f408797ae3c1c61f4031801600c40438c2901d633945e08c730152181411c8159053e1a92153c5470acd0a7e078850b02510566013804881d700c45e08d3b19ca350c0d08ce51a7600c45e080871852009c0058049028a346405081411a860c1435286af1dee3ad43b681fb041a01b407582630bbe35346a383cf089614a40bb40eb84760562043c00b0136018c0188bc119ca34ec0758d19010e06846a18239053e00a4639429f80923bcc04a84171d55068608286a50092000400186b2820b0c140788ef70342001c0fe40eb801600c45888d3b19ca2c3c082829f054e350c0f68239013623f4114803f044a055404080eb04c50a9e5e08c73015200a40d082a70db90a7e08280311782002c639802905b21a9414f42d999ca02a469d8e9101e206846a1823907ca170c1a041a1860a04a2082c00b013600c45e08d3b19ca050447e8d2905b234fc015817f009231cc35386f31ca21a9405482870d1606840d280c5041a0db408242d98016339469d803105b2350c11c8bc111fa34a4015828304b6327216ccbc111fa34a4015809b060a10fc38382a79de60a7e33d804a820b01f40208d44806b09e41914033860a207a018c00b1a7600d40198d19185233940a281e11a5200c4109806f0d6e1bb408281668067002c6728d3b006600d468c8d3f03c234a40438c7302fe02a407f86cb0a6504166a385371a91040e0fc80ed9d5a3a1c73d4087828631ca01ac0331a7e002c69d8087006a30a463980ed005e10f201acb11161e31cc07680390472027c01a82e7041a3c1c040826302a60554075c5ad0ce9021e69d8ce50016350c0438c2901d603b60f08d2881d705fc10c8c72810f34ec6728d43006634fc00581e11a5231cc0bf80a9006a1acc1f082e680670794005c0ed010e002c6b48c77020a35ca005c08719f2354469e80ed1ad2002c0198bc501d634741fc8c2f004e051402486a50d4e1aac75a8ed10dda01c40b384331ae103ae6a88767195a03ac0c08103185e009c02486a50d4e3bdc7688e5103f2084c6968c770152051c34580c300e20d2c23883fb06d235bc0bcc0430731040e14f857502f2040c6ba41798132018c0bc841708461d220bcceb50d4a05e214fce2f1c9a1ab40bcced518ed03ae1de8181009e1a943538e751da239447208e2f054e0a7c63b80a900521a2c2a780eb185e051c061807108a605a61b4816881d7018c04c86db1aed00ce04382d91aa203b40058d3d19f234740198c770152050c0bc815700b231dc6b98179185e00bc0c0805f1aee03ac73d8eb51c8e394437386db0186059c25c87e881d735a46b98d770ca6105c075801b0fd637b470940339ad234f467c8767195a34742668c2f028a0d44019808d1ae2017428f8339093e3ad46ba8d730dce14b40b3451f81ba007c1d9403380660182285c303068900ce1ea8d711ae635bc29b84030066059c0388ed10dd1133669e81798302))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c77b8e751ca238bc31c82b50e5a1a84390873b020a0cdc0fe82a9018202a418541058a9a37e408285a31922180c054834f0d1504166468cc50c0602a423980c281e31b6413f828106320c4418b83030c22187408884a3085604540728347011e090c26c82eb19562e5c64480a9020a3b540bb85230d4a050426780f1025d04166548529194e0f342f3841d020a3b52175c61d0c22128c2cb80e508120baa2cbc42b0c12185c011835b0bbe05b429c807d1b9a01fa175c03f0b2e1c1c7798ed505d62e522cbc1fd03f2060464b44098c221874251842b01ca182430b85db0bbe05b429c86750906102403f8083004a010401f820d0bfa2e7c64c817f0b2d102620485b30b5a01f4012803f0bd217f62d18ba5194232446608ed5030202a41a6868f0d4d17a66658cc51932330c65e820f0bce11dc46245df82ee055415e45db88560d6c6fc83f50046145c03c817689b32df46098c0b18123b540c086a51dee07f42d18c0f1bf2136428b815f02ed10de14e843683f700bc10885db03f61c1c7a48ef30d72012403781471725176e1088df90bb62e942d18b9e8bb700bc02486a71da21d2c03783ff028e32322a7cc5b189e31645c383cd0422009c02586a51dee153c0fb8c4b0302075462645cb980e2fac5ff80ab0b9310747fe45c38b4637e460e45c1814e051c0948f4b0199165e76a8fbd03ed164e2f384ad049e0fec1ff82111bf633c22c8cd1519ea179c108824e8af3010c011454f82fe084c0fb41f982fe083c0fc4533815a038a297c42b077110ce21284328a5b09c4290c32f0529147e18d82028a1719041788e128a13026c04045078a8e1592252c44f094a11ea282c7a30f2d135e27c853c899b13d433a449989ea121a240c6411c2511c623284e688b718642b5445388be120221fc23f068d10f628c83f488670d6c1da441385f6197a1d0c5ab0bed0e5e1cb801507410fe61aa839887cb3834306856c87c31ca414443dd89de117c241437984e60c8a1b6c26d0f32158c2fe847886d3117c243435f871e121a1abc1b5052d0d463b98478867318642b6856b00860d5c1cc430f88ba120a186c271052d0c1e1c7857085ab191c06b82d485d313cc16c42e780be0f5a16cc13509cd0b362aa85530045097e12b825e85630ca433a42ad82de0252155c0bf02950a7e134830e850f062410242858a9216a2141c45109ad09be2108eb484b7018c04c809484ab3b247fb83551ba1089e072804b079a323a10fc02d0792013210cc4f902c1085e6818c7d028e30da10ac03900fd069605686e2834302b409c41858b66104a0c1c61f0316008c2a981b8818b0cdc0c080291daa029c35286a70d1639d477b8e511c8238bc0fe8639054a0ab4157854f1dda0c2c062873d08a61ea20b5c1810b9105a623284ed0a2e13920b3c12101b505361a9849f02d504fe1e586530b3d04ae2bf85830c3d040e0ef8c9881ff19c42f740fd86be0d7430f40ed89ee102a075c3590731021e2d685ee806b1ea4019c78909a500c66ee853a80170a7406d40018062002c000808701d631d401a8d53066633c412480a90052012435286a701e23b4472880fd01da03041428033185601bc10b870d1dd60c24094403399e200d46a9802900921a9c72880fd01da34ac11c803311f903f601480490d4e1bcc0a081471856026c07e88fd00fa34ac106817d1e1900d663a823919e200d4615814701fe040c65240ff84720afc1a340358052012435280f119e208e407f8103194a0a0c01a8d1b06062002081c02900921a9407880a90d2e053207fc0290472040c12d8ca481d7021c0008cf10062002c0758d651ab6354c63a82a1027e0924054802900921a9435380f11cea3ad47688e51037a070420b8185030615dc2bc8d67047603fc6158147025601bc0618451042e1c4430140ff80c64002075c0010062021c0058cf11ab603fc0758c2a82cb02840b940eb804e01243538e511da21a9473a81df1a5605f409f81bf05560ac40758c74827f05f47b18e530379040e04d81410206059207fc09b00c6077c6958d6502fa3d8c3528e751d6a06fc20b85771ace08ec04a4087800200c40058087178607946788bc303c234ac6a9813f02ce31d411c80a901fe0a7c36341678282377c0b2cd1b028631d20acc271052504fe5e181e11a5605f46a98ca5054a397c32d40878002356c0058bc3006207946a98087054205f40de86fd0e6e165a076c0a901fd021e0f08d2a800300c400080ed010d04b621583ba81db14243528e751c820a740c08ef707c607f2043c001010e002c018812d1a063074013818101da01240fc86a5042639d466c8e410542077c67f412d9a0604b4669809b030204fc67f82a11c821be437e8e4d1d5a1bb435681f902ca01241068141004a01f209fc13f1e663d8c0ef8cd8827f026c0c0814111fa33643058f63041a1a9c041807d0de61d541fd804118ce341c687802b0ac20f240d280bf06f104b668188431a0606047e48c8d0222319c01480490d4a39d477b8e4103fa0cd44304087800200c40058087013602840968c371a4236540a282cd1b2d04ee0258f2f00e104b60c0830501da07f2082c6af0eda1122081c11102e5021e01880010302021c07681fd060a0c1c61b802700921a943538e751da239447208e2f0c7231f4075c0f101d503b63838ead1de6) (q (ReplayFast.packedGroup 6 0x512017c127029213d4017414980c6019460d808902ee33440a48c648093005c07182270092203a0a1c14318da051c6114049802e038c18781fb0ff6023c1a087f3005f005c06d80e5009200bc025c335102d00be3f3812704d601a40318065042e0c2c6328c1b0e8200bc0a4878d19a2202c6ef8451097e2ebc26a804b083e38da024c7e7002e036c0728065024e08ac6828ddf067a01220a2c14519a10126047806900c60064032819718d2342c60f8bb7054200bc0248ce90d4a074413785851a2908ae031806518d233540a48c1e844f01a4032846509d507ee0fd82138cfe205a0fdc01701c607ec19e81f7102907ee031806502ad051663281491835050e0a1814517f107de31f8e12832f31ec6808147186506560208080831706540cb861e82d7187c0cb832282ab02ac7fe415387ea3fdc2788470827714ac2894111885a0ee2082c03b00c1040e1b98da481e319fc4f240c5818627c434089ec81871a1433f89ee8183119416c40a78a92159a03ac229012a01941914073980203dc5f4407181322ffa037c3cd078632fa014c58503a10006000829d0c220d0c1398e0d06010006308861d053a045408884a3085610dc36c8155045200a403580c31bf2029c0008bb317122eac5dc802f0b4601bc1a3824304722ea45d68181042210d4039406f87fe2ed2000c0e5022a044430e8611094610dc14e86d902aa00a403580c31bf2029c060848b015603343678e5b05d6000401780c51719000605580cd0d9e3b44035842b04520a7436c806f00e22e345e186650b8201d418181f50682090c0004071815603343678ed1018a051c03840c581562e442108ffc80df10ac114806f171a0ffc5c7406f815617040a38303068208e40378bc307b63ff2037c0cd0d9e3b440378ffd04220f6c5e240c1973e2e1c5d28b93005e051c5d083ff00e209bc35840a78c221874088829d09461b64215843704520554014806b018637e408a80e5004e029c06280c101e2041408183ff02760122081c027195a315c6628147079a3cc4109810282771abc3b686a71da2009c0388141028e05dc62d8c5f0a520f3420e8442820b009c6548c4f194a0f340a383ff027503c6013829d0db237e40788ca9195632941e6841d0bce0ffc0258f8b088903c614e86d901e2090c0a940f18422009c0788c5f020a3132078c027028e03c476a415382aa1b641a0830303f6153a060c29d086e00a405380c50c3a184408884a302aa01ac0618347004e0a7436c842b04520444072826505ba0ccc1218239018232c464d8153194503060728c59194e327c0a380c0818b184430e8111094610ac114815500d6030c6fc80e5018a044430e86110946055464786d9192201ac0618df9191a009c11383ff0d5e0d1c3b68239095a322a053c029004e184430e8111094610ac21b8229053a055436c80e5014e05ac0c583ff08320d1c11c80490d4e1ab43578ed10d321db4038814102ee14a422183cd0b2233f20c5c0a7004e1b64215822902aa01ac0618df91a22342c1e6804b0d5a1abc34c876d068e08e42c98cf882d70a74072861d0c22044425184370052029c215822902aa01ac0618df9018903c6797806e818b1b646848cf31a260d1c2d182430472339c0b58cfa8187145c0618343065605da053c48b004e02ac0fb4029853a1b64072848b01e2029c055818b018a08ac0148ffd0842321a115c4191ff900a601480e503ef395c06640c583160a7421b80a701e202ac072848b019a1b3c72d82eb099e04540aa80c51bf2018c07280ab019a37ac3558ffd1daa1c4a0c5c29d0c3a184408884a3085610dc11480a701e202ac072848b019a1b3c72d82eb099e37e408a8155018a096c11c82431d5a3a6c1158bc517862f040c08343060607dc0c5820f177d0bae1f1813084570a7408a8eab0db2108420c8be48453019c11f8094818b0394055848b0db203346f586ab018a2e142e48b82818b3b542e540a781e218743088111094610dc08a80a7048605d2053ce8306220c5c14e81550db2039405380c3018a08e40ba40c38a2e05dc279815e814f09fc1408311062e0c0c0aa86d90856039430b848b00c6096c11c818b0b2e0094020822904562e245d58bb717522ec45d380a7030211dc10781f70e0e1b2c37a87830d26030c0d1814106ce05dc29484ca845710ac072848b0456177c294816d05d6012435286ab0d5e3bdc3c2876d063206040fb820d041e020c66d8cdf19ba0fec256431998c233d467783c708ee132a175cce119d6339466b85a3066d08ae03185da8453018c6768bad19c6318c67e8cf70302029c1e3804b0d4a1a2c1a685db19f1031660b8c1917d62dfc6108c150b8603120aac319068504be05380ab17d503c614e861d0c220444251842b01e204bc0aa8c0d04720d1a0c5c229007e182430b861d0c22062c03183430502165a0aac111022a184430e84a30856096c11c8b9900520a7436c8cb1047e328c1218c9b01ca054e02486a51cea38bc2bb8cae825f31445f4823904b503c614e861d0c22044425186d9086e045407286090c2e0d1c121823f01e231345f48c4f170e317c0a98177068614e4188812e82a70a7436c8c5f0c12185c0a98155025f041433a802b005a312c1158c54820b01243528e751c5e15dc62e40f1853a10dc0788342818300a476a81810d4a) (ReplayFast.packedGroup 6 0x1ffc2788723101e1f543ae819f0a7602fc1ec8817051a099c492868312311d7629d866306061fa43e7875d1b9d205e2a487250f6616942db85ee8fab12b43ea480f89e21d8a403c14502ed1c8e05f83d90cfe27742a488bf033e17bc2db85a50f621c8c3cd828f0c9e1592400c26112c5157e2af88f28fff13c429d86f487c3101c1f0856685570dd403682aa8ff300fc04247f58c921bfa3f9c2e1069f0d3c35b46d589e60cac36a47e991aa1a0c46647638a761d5a3aec68311690aae05f84070eba1d8c3b986e508fa0aac226812309cd1f6633f88be8e3315342e285a48da301b420346078da20cac09a815e89bb139c3038674865319fc51343218e520a3212bc429012907fe21485ee80ff0ca433187d90e3207fc12b87cf09ba0c84191827900fe0d1a12bc6ff0fb207fc770871904ad1bbe34386ee84af0ca43e486eb0fd2188c12b80bf0f6b1d9c44442578f6a265412b89da8f6b19fc4cb89dd04af0dd412b86b70ab71e7c3d087290eee156c146425783360974116407f8116024c12b83f5045e005403f478384ba06c4116455f8b8a23aa2adc60108f9136e3bb847e843b18b44dc41ff83fe1bfc31087e90e9907fe3ec87190652198c2af86210f9e1fa426d84dd043a1c540f983d90dea1d5c14287b10f6a1dcc3b0840510fe1b3405f83d903e61d5c14287b10f361c8c100853503fe36dc48c898d04b61adc16e819b04ba07a20ffc1ff04f21e0a29ac3630ab51016341888b132e02fc1ba847f0a6a10122afc7c909da14ea10ec5f7043a15b42af85ee8fdb07c410ac21504651fa627682b0826f11b409b84e68e2702fc38947e784ba17da3f1c35b084a0fd238cc4f3026a1c623f0c4290bb91f66194866309e21f623efc9c71b6a26e23eec2470be50ac633182b08f1b022c046878c8fb7143426947d98cea18843eac53b0f911c264e3867f13891a2634486870e111a264f6868913a11f3627b853a8f931f243e5c6870cfe274a3e4c9f10d062742376c8f10d0e1bb23e0c47d0f7f1ddc3cf47a386c60d542b5478d841600847fb4787870a0f8a3c2c3650ad51e0e31086630c3e172c32083468ee31c8c147447980460a04234861e850711441418e1108f11d9e33f888a8eb71884062475793ba1a0c4e44193853e064c154475593521a044d2474d933a1a0c4d4474b8f521ec42d447498e921a0c34089ce8e9327bc34489d28e8f26e434189ac8deb1bd4473474386e638123a0ce8913cd1c5638a89cc8e730b74709471989ce181c33082b08e2b1a0c4f547138e52096a388c7a90f611c3e477868111e51c3633f868512051c2634289ce8e0f097437347058cf611fa37fc9a90cfe269a37bc67f13b91bd634188f28de7022c105801d02711bc62f387468ddf19fc44946ed8cfe23e2375c8f10dd319fc479413b883604ea35ac62d0d69144e312851289af05b426b46e78b5a17da36ec4f30db91a76277869c8dbf162c2834029848a00a2060c4f301811afe13986be844308fc11046d18da21b7c04046e386aa121a370c1e50be91b7e0098015040a024c1fa46dd826a13a236dc6710cde1b5609a84e70c3a0c8a369c66f0a751b46045808d040a00841fa46cf885e1b2e12080948d3b04d434e46c784f20b4a0bbc0bd02ed1b0e3078e0c8d7f0c9c18e46bd81321c12125c20f04951ae66c38d8b0b46355a35bc375014d1ad6254844f09251ace27a84828d6302842a046a191ba0b94425469f892e3862270c0b509c1085604b82148d3b117c27345598ab2008a0c7c18f0dfd0dde01b83c10ac20dda305c4f90662182a2ebc18703a117562ea80930bad1a5e2f58dca8d27010403e468f89f6121a189c45108f1088618982208d17186424344478d3a111a33dc7790e520a3a332ceb51ffa1a94731465b833e0a3c17585688cb31bcc38a460b8b5e19d2002c6e10009181634f86548c0715442b645df8c4e177a2fec4fb061d0d7e22e84fb06bd05f60be8e468bf7067c2b445f98b5615aa2f4c64105ee384a17fc34f0a0d040617f865e81cf039c5cd40fb8202041c07780fb18a504060808c6b01ea3122080c0e90202324a145c7210515177e1978dc08bb718dc35e8e208333186430e81988b970ca418f450f8a1e1da22e4c42d0769170e046808b0bb90fce1aa83f289c3138471245c1865637022cbc4d10261164e05580d288cf119c1b1861e8b2302c424d80e28abf10a41b183f48a9f1ecc3c5453987b21692294c71f0e521a6c3ed855f0ca9144e22e84d98c8e187a265c461073512b632082f51c2512461b984378a92158a21ac647094505262fc85fb02911026177852c87f30dc42cc856287c715442b543e18ec21e7a1c6c56d0ad6010c1fc437d86fa0e3401143db808202121a8c5490aca0d3e1f087a0869b1dbc3bd8490868302ec0bb433d86ca0d4210bc4f7042d0cde1ba83198ea60c463bb847886171ddc3a942178b5a085a175c79d0e490b6613380b90515096e133828a845713d4187421780d2018c20841fb8a9215920fbc3df09a5050e034806509de050a0cbc63b1c2905de22784ab08f5052623d814585161ca43bc414388be13aa017c02f002e036c071881505fe07da025c7b30e7d01263ce8562805f1fec017804b0fe500be3f981fb0fce023c1a0804903f61fec00b80e3011201a4017880f02d205dc03180650286))) (q (q (ReplayFast.packedGroup 6 0x150c280843f0a4e048c0a7842709aa103419e87889233198c195803309f2252c3aa48f58336067c47a82fb052523260468526831f198c195803309f2252c48c818f067e0fbc464491980660cac27c8663127a252c464c9c70dbb1a044e143ef8656224c01981351c1202541f785190db91d760a785428e2b0dcc4fb46a3930e268c48989991b76152438a455989fa120a2abc6a3051114a62ab85588a3b16b41c1840a89e718bc2944075927a0cac09a8465018213cc18f883909d6147419f802107ea1d7403a4831826a10fa407c1a90366008a019c0330f911f7e1ba84db0d6d1d5e1ba86b70f7e0c4a294c26705c21a6c18c85290fa20a242b086548e2b140c3c4470b84c217d2290c2f90a4118fe3cc84b103f517062d685c088e30f6414242fd924e029a113c26705be201a03cc7bf0d6d00ce23887570cae0bf431f822700f21c544c689bb07be12b44dd803308aa26b2351c2eb014d00ce2a486f51376274c4d689190a1a00ca17ec273065624d2178c7bf014d089e34182fd09fa089c03c89c7132e1c541ef82f1061e1a0c45f88f3033e1c542a487470fbe1e2440784ad12490bc64e3870b05e1089e17e84fd0656198c11342fd8d0618fc3a688c905fa271c4cb88f30e2a22fc1ba83df0a92067c2b3865710621e5a25ec6a30f2d0bf6464863f0d060cac13982fd09790c4618886b6919301e431fc32b0cc613fc113c94b0e9101e603c894082d718fc4a740338a0600ca03cc0c1026a14742798663057a030428e832b0c42119409a863f02d613cc113807910d30fd41f8c015115101e6279813506560fc403c827e901f140c226880e8eff2324499892910d1140e133863b0f5112c60cd829885e30bf4139832b132e26e44f5886107be115428187df052a1e24178877f0962249225ec997138e27ac43089a9097a0a0a4a7c2fb1c25252e2d687ce929315242d3494189e604d419589410c3a241e483883882d7198c0b58838928313cc09a82e91137226c275407980f2057a49ec13512770cac21f4939833e0d422a7c54f0b4924d617d8294926311f43df8436925f163c283492985be10160cf8392801b1e4c006428387be0dd418982830eea048c3d984050645249e7078796921b03f41dd490b86ea0c4c2b4c7bf0ad124261ba877088e311c43e44523894610ac2914907802622a2238c74907cb16ac1f284710cbd240e3088e0c91f7109c76448f9915201040af48d98c22384a21fc323087e0c7a403c0bd100d234621383f4919b0dbc70248c58b56180a460c5ab0ae522a60ad815f01320202453c4511b7522960db85728ae315540d58570898b267426289728d431a844c148a390fe20da44dc4270a49210e42189d09127019400c883890ff21e443f428181ba0b4213fc27f0502008a448c06500c6057a442c62f0c5a245243fc92305be217a43cc2e105ca20fa43bc4fd091121ce32281cd0aa21622435c44d090d210e17089188fb716243c3c42d07651b1e2d8878686d3188c2d885c085b711543ed418f8c8209e4195831d063e063c09982da8563290c1ba8a1a83ff16bc158403f807e0da40ff8ec908521b1c371c66f0bdd1b1e1b4803f03fe1b1c6e441ff8b5a13ec0ff8ff70d8f0d84371436987ba00fa17bc4ef06d10b6e16d86c705ee0372420c19f101d20e6191831f047e0812418ce0f0fbd20ae27a853a901f1e6c4078566904b36fc32a481f8aaa06ac2b6481d8b560f8a40cc99700da22fa40bc137014d203e1b284868fff13bc22f8043090d1fa62d585ee8f4716ac3d18dc88fc30d1c18e47d584ce0cda3b8c311086d1d8e227837309220c46188879e8ea71a1c4e4403f807e37e22e0c6630b811c8e505868314011c661ba836c828f051c20346db840a0c7236ac09900f912960ff8ec885ff0c543f042ab915e267c4d08913033e163413382e105fd00fe01f82ab0949181e16e865e89e310e43d9821b0b4a09242db85f4894b1b4c3a6440583e60a12155c03f0b5a16bc1ec84a5080a22142d6866f11da13c430382ab1321181e2d58a430d061b4c52044f18b5e22e2202c03f0b5e16b425283d909e2181c36d8719033e0dd435b86d50f3e1d843bb84050d061b4c43f44058b5a1b4c2028892828b051423f4719807e16ac33787628db700fc36d86830b5a1b4c4c646db8b5a265a36ac0bf0ab6029a26dc4db0f3d181e01f86070d0616bc36988b48c0f16bc45f44f1807e1b4c37a44a58cde181c36d447183be17da20ac2670c721a6a1fbc2610bed00fe01f87e309e214ec3a6439384ce0a2209bc2eb051d00fe3f184f1007e04dc1fb43159e7a17da0c1cf470bed04de19584f107de04d436a84e70c3a0c7c3ae8228807f1f8c278853b007d01fe13c864505ad00fe034866300fe1f8c27881370e4600fc31183f107b21bd43e487150cea02fc20a86830306119431f84711c260c5416e861f0aaa154401189cb07261c642b987b103361dc20c1c68312f21f243a384ad089e18cc253891908f6099c3b787790d361ca40c144158f921bd405f865713a61f243a384ad089e129449287790eee099c31d87290ea6060e1468545033615b201fc3850ad6186c3118385082a15ac2b986190c1a00fc0c147238fc613c439184dd07ef14ec1fb887e89bb198c195813509b91d7603b815e8e471f8c27887230a761c52391c07f0fc6) (ReplayFast.packedGroup 6 0xc20c9c15700ca1462092c4f90b56188c33a8613071a0492073c15701ce048c419867f109221bc41a81931079146627c80950a3214fa48cc5ab0c061f1e0db87c68eaf188c2d58756920f117c2318e249207186c30687ac920309e43a044e182da14f40ab84e10905129e4c184a7136d01de03b84a9097e25d207dc67f10c1039e07d8bbb01ce2e2a47dc663065616d247bc5ab0ad9236e03488da91eb19843f984d889d308d410344d988ca136215ec2bd09d121b62e185f08313062410440e9979634046a08d5518f635f465b80e91e99211e1398294907702b406d4833908e21b441d8833032707d40c948db86aa008a46acff90011234e06e82d69197091c2ee48c788560ed23abc66306561d5a45dc6450fe6187a0b3c95503ea27aa08bc167022d228e16b80b10c3d224e3f982d290d315b430d829290cb15b430d829890c709d413b80228fe709ec13e80228fab16d42f887318e6200223dbc953066a248a3d6c34505a51e2e48f85c51239157e2af88ec829f0fbc0a7477f8c8e11a413e861e8ebb13f46dc84828eaf19d427c87c88e83191c711472981ae0b42262c61d05a512ee43089f105ca23ca25cc4bb1306269c25c89d08977131425f84bb12f11afe4a283351225170613e82d2830b13fc0c245bb868a0b422dcc8d7066a236a2dac4f90ce9140e19582948983216c4d984b512fd05be281816f0982129c4334503943e219425a89fa829f053c4d343ef87de12a41f784c310a105be4fe84ab10c501d601984f9065601d413c88930a0616b42a1853b02de3772299c985096626e2281c07509ab12b4062443d90ba1a0443043ef933212dc427431f87de37620a7c9b70956217a03ac03309f20cac03a85ad0b82150c29d8609063e10fc0a7841107df09541f68de2866f244c17088e080ef25cc259899880eb031403a88bf0d0222ea03ac0750b6a00ca03ac65700ea1d043aa8033065613e470685430a76184431e816d0a0224ec1f78123029e149c0498427068e103418e836503e61c3c0cf80a70f2e1e8470787ad0e52252419b877f00ee135219bc5bb0b7227920b5c16d06790466299811880eb01d40b580c480eb09cc01984f9065610fc14c813500ea024c17ec5270a7501d61a382870d7d00fe03a803309f21a742818649066e01d4312832b087a1704010875d0cfe3b8438488bf132e00fc0cf83df1a6a1edc3ab81230c4a00cc2e0899709f226e422a84891b760d9417e403f91f600fa3b9c91f10b603244d9475d8a06192419b86ea8eaf08ac01947158a920fe2351c64911460b8c46b45a583e61692281c075006613e4281869d8c3a120a281c0750c4a00cc21e85c10042198c27c832b0cea0cdc34e8ee10a92140c359848911aa11341b281230ace1e5c707870909aa1404369443d8d3a0312010c0330656117c09a8839004210f234ec03300ea16d636186b28b530bf46dd443d89f21a7421e84ea8b4b0f642d4450391e2067c45e44f186a60eda26ec87f11e1135e2a485a4866f01d4019832b04e60a6444981b303520c8e6dc86b285631f4c32a407788a2113c515407580ea192477082b104f209cc304826500ea152426e80c30b8201dc191833708a2135c44e8911033e1d5a19bc8b3122e262c0cf87f28647239446b88df08a218bc19b40778c12170403b42b180ea192477080750fb20c8c03a84dd09e20ac4019864906561bac281819f0eb913c631385c1065613c4281c6490cfe1e2c38444f1865604d43db829305da24ea26ec7f500e90ac618f82b089af1524279441384ce24e2191c0c300e90c4e407829285e31a1445d428d88a2113c4d540c18d0a269203ac07512060a3406042e986ea1c52146c6090b8209cc03b89a70dd627a438488bd033e0bc4141c3751329030603a8903018901de30e803309f20cac09a82e909d61464434407580ee195c770828d00ee01d432b803301820cac1418708851b01dc32b86fe8183145c060407580ee195c45e8075018a00cc2d685c10cc6177c26e86eb033e0a32178c2f106250a36191803280ef01dc146832b0dfe0ac43848ee105070a0c4ca431182da150a158c32b026a20e4009832b006613e409a88a8851b00cc46a8123026a0c4420989c113460a344d984510a1a13543c4877306260dd44c8428d88a20ac446989010626067c3ba876f0ef21e7470787290ace13542ff8501051a135c05e886e8623235409a8033065613e433187cf0b6a104c18884f113320a0c4c444f18a922354091832b08aa13c428686a3050613543c484ad1222140c46f46a3895a115435188e089e3115446a813502460cac278878b8506265a188c9ab0a920c444cd84ad089e18cc4c589170faa2392188ca111196288447b8375089e067c18844f18a92231c50788f507be36ec3c4878b0f36029c27884031bf2369a46ac033031f0cac27c890680ef063c1958893006613e433188d5018a16b42e085df063e137403b87090dd622f44db850d1232053c6ee853e9233067c44987b71bba2c0218fc5ad063e00ca46ac0330cc6235406285ad0bbe24140cf831f0ebb137401985c1064713e43ae832289bb16b46ec803f084e0952191c32b0f6e2bfa18fc4f9065604d426e831f0646382428c822887df0cac09a893d063e0cfc1f7433d89f2150a0c7c18f00662464706864108a2133c27c832b0a76)) (q (ReplayFast.packedGroup 6 0x6045f7820d17e6088428f8203062e20e2000c575085616145f88c050f76137c04a8bff013a2dec1e7815d17fa02ac000415d88323e4a055c09d01560f5a000c42b0f76137c04a809d16f616145f88a6f14da1aec24f849717d2253c039812b02ba39645fc800117ed137e602858517e215d41208bf31c5e3bf438b8bff0bd6094a237c3fb0fc502ae2bf85830aea29bc53680ab048e0d1c1a282790c3e053626f869e81570d5421380ab17d6138c7fb40ab97f216145f88355084e29bc53680ab029a2342055cbe9129e02ac1578b7b038200f404e83d50dfa0ecc0308deb09160394066414d829a15fc1aa8069070e0e0c1d58591117602c426f846e8b23038c2c880af0255253e5f480731f912536224852b18011ee620e83b3076a122c24f85751806300433e85cf02761e3c3dc494b8bc22ffa02bc05707ad240e42688df05ca2652450c68710a9211e2d7825d12050cd644e88a1066a22fa24ec497093a06422ebc5d703e11ede3db89f08a9f211c4d3440388aa153a200c4ff08150ff61fe8c7f08022ffa1fec40307fa2ff2287c50f088b0ff42224019803208c24a2c80f052d1fa62db87e8928307340f7493d865e13f4448480385de0c3223dc44f095211ea093c1f500d2018c033806500da30ac60b83df024e200a49dc1b51189116e1c4845b09310066007801912751eee10987ba927709740dc454f87be153c26942bd8cc20244034806505791eee048801b0f76205249ac5b31b851bee17d86fa9267115420a492997de15845fd49278a4a13b4275437980ce019419383789233023c1a247e78ce21f9a3e7c25d0b5e17da345c5af0f9d0c1e27d838f0d160c1a481c32d035a08b2371c6e30a7523ee34289b491e30dd421b48e782da1ed246dc09d0209222628b853a8cd719ac2fb487f8cfe26e2437c5ff0511219672285629093151c20a4337866e269a3eec2590fb90e0617983808c4318843e4438d85e60e32423c889017e23c2421c259039207ba336c66d0cd600c241ec3990bdd20ee133835086c30d8426f8ff68a27189416b88a30a2603723e1c0130f850e662178398812f22dc4ef81f5129900e601c8096897b11442a483750ac60f7c25e4835866a09ac18441f788aa07da419c4fd090d0566176815890470a840e044c58c1e131240dc1cd03d1204e27d84888fcb006c1cd43f3884e0fca3eac0b101c51f1e05680dc8f5b10941ad83ba8b3715dc76d87010f56166a3d1c6710bed0a2e05e828a8f0702fc12d475d81ae047a298c0430a6206e2222c41908891d5e02181b886af0be41ab46b990c60a52354c32705310d8e30c84e709d60d8c46846a78ce6120a309c067047a0252301c61b0c1a0b5a2dac2690d3516c6132869a87c716ac1c483e282bb0a940ae418580f606122b8c4f70a85147627d851c860f16c4183440f864e211a206c40f0cde10322aac69904a5146647d803289d309740d681f089c313d42a144dd865a06b414944c18ad6207c1be443b865a19d21ccc23b0875060e0c185ee871b017c1c0c0d7023900162d58005067b0cbc0da8864800b16ac00284ff0f92085c018c5f704c200c219cc06500d213aa119c0d9118e128a0d8c645039a036416b40eb924a0b84479404181aa0b5a013c2590ba617d2002c5ab103e188c0028331036209743c185730ada08cc03386130c361834020875d01d5001601387c90b56207c00280a901d2188c47d833d02520ce41db855102a10cf627e84e100c61d7219cce1b0009055e25d867f1029054632281cd0fb5025e04b808081d3154c1c0856a81cf246440e40058b561f2419e80e9000a17dc2d586230cc216d447d84f90672207c12c815701ce054470088db09d5064e134871082af098412c8081032500162d585f70c4616ac07481570f9223ec3d180050cd20cf412c838d01cd0e5633f84ba800b1f542da81e100090cf63e4802702d604a20cac84311cd055e2b9856d0aa60e62094c4dd10fe1a8a074c5ab004e0b740db88a5007a15b40f88613071a1f22013c027074102a62d583951149009e01384fd0b5602a440e86030aa20e040e987c904561f6c3078482815316ac3ab825901521f240748026824b27942a689ea81d31acc30786190c3a15b40e981df0f59039e2b9856b03a6077c48140a9804e13f42d580a90d1615aa054c0e7004e0e0405481df0f9209840db808109fa1d5c27081ab09d2096411586b307ba118c3d18de70bba0cf407482ad1046206c25a87e481d3130415686b91026165440440e78152009c0f081df0d5216ac31187c90b6a09840db81d303361d5c274808109fa13841a181410456039c0a880e101d102a612c8261004e13f43ab85ab0ae615b41ca81950aaa074405484e10f9102a6180806103d9009e2d585f70b5604942b5860d0c3615cc3ab825903a6077c3d680270b5604942b586130c4620743e485b509f2146412c816f01fe02a429d40278b5604942b586130c461d5c2b888a50ae6066c3e485b50a32098404081df03c2082401340a98a361772013c3430282039c0a88d7f179636246aa8c331afa31ec68080270792013418280a90252396c35340e782ae20ec07345198b5604942b981df03c21f24253c16d024104962d581250bed05be0b7867f094e1bfa092c7c9024a19a41c6c26109f216ac31187c70ada186c30680eb001e) (ReplayFast.packedGroup 6 0x60460380b1015e29bc536812a8303044c0e08bf5046a08dc5f98bf103021be40fe85751c5d07f608981c117ea08dc5f880ad17d608e45fc823517e60c1405783250126007c1dd8dfd1806301433e857712d506060568beb022607045fa823917f208d45f98305046e2fc40c08093014a007c7568e5b03fa04c42d184428383093c47f869904a6178c60241138666301c127822317e20ccc603811304462fc40568beb0416209c74581c117fa08145fc80a5003e3b8c14e8349060604c42678ff683830ccc6038421040a2fe40568beb015e02940e080d91bfa0d2460183030d22165a0e0c333180e10841ec820b040a2fe41118bf1015a2fac05880a5003e0eec2ba82cf0382300a199c20b040a2fe405880af14de29b409588ca859f3b8c413829d1d160d2418185968417088c5f8820b17e6060420b842d180e044c723420b884a02b45f58417104e3a2c052801d17fa082c18185970856300a102c0ad17d602bc052801d06660b3c1ce8e8b07fa10bc214820518050ff616780b1015e29bc536812b07f9110e2678ff717f90ff62ee82ce840b2ff42cb83050409054e0a9809c87f7127c04e439d859e02c40578a6f14da209c19d8c0317fe10645fe849f02561eb219dc41b17fd08161028bf2859f301c1118bf1022602b4199822317e202bc00e820517e60b2e1278f80840b082c2e5820484470e741658bf9015e02c45378a6d059e187c06c829d003e160404e83bb180e105c2158c030cfa23fc111833a873b02c4057801d14de29b40e883778b02161c30f43599806165c5fe41538852054a0e3c57506b2071c5f84359883a3f721a5c7bb085a3fcc0508bf717da041c3a28c00854b080c60242a3877a14dc60285eb08de112a150cbfd07fa1064221424d8aaa1daa0b1c42d04761eec02d4051980a01441ad8bfd06a62fec1a58bff081a0ff420c8bff078200f45f68c010a6e27cc22187691e860ddc5f781e117ea17ac4fa8155834a150a028c03d17da231c600805117e216146038c0517fe050620e85370bc20f2c6e5405180a22ffc01e8bed118e15d421583b30916127c5f4824d17f23e040aa8bf302822faa028cbff08560ecc24f8be9092e122c463857514de29b420e8419180e2ff40958069049a2fe4085824702c60a741a4805104fd09361578162841f00f41078bec80c30054030420f81e630020eece55009d075e0398b7a83470f3c0d141a58cde17da0d1c41b1f2905fe151815d83b22fda09fc5e304a504562468c00821f0f3c5ff409d885a0eea01ec115007a076c5fa403d813a30143dd811503460574603810f007a178c09f8c05180e2fec20b842517fe0ff41e086f0827f04540eb8bef027e2fe43dd809d012a184c0e48bf3034a083c0bf8beb049a1a3479541a3980a045404e81a318061eec2158095048a301c7f98bf50bc6184c5f98be903ae0a845f78735041e1c5c12641a3822a04fc5fc8be90346301c33e81dd05422fdc39982a31bde0cea150c115027e2fe460281dd17ee0a8c60080f907d1068e08a87bb013a05761228430822b30045ff815d022a1eec04e842d06b22fcc04a811517e23014123823b17f22fd42f581a303c62fdc15082531bea39020d1c18117f62fbc4948037041e05f432c81a282bb04545f8803d06b20a945f94115980a300408a83cb17fd0456602839d180200f408a8bf70ca62fc4603857702ba2fbc76d87010f56252c2cf403d807a0274773415d980230145f88c070aee07840f18bf517ee178c0ae439d980a2fc4603857717f60fec60083c5073a07840f18bf517ee0576329859f0f4e39d441181bf02ba2fe21fdcbfb180a2fc42bb85e317ea07940f08bf717de24a476d87010f5630041e286530b390e765f789290b350a960c08c0501ca043c08a8be917ee0a940de86fd0e6e0fa209fc1dd17ee301404e87bb048602545ff842d180e17842158c03082e076c2fa8c010ca60f2c29584490ed21e542d0813f0aba15d40eb892906a60f5401e839d076e08ac4ff416382c603421ccc3bd07920ed41a98bfa86b310b404e80670d9504be11e8bf3046e2fd41228c07012610742f386c51cf61d3c72d85cd0b9e168c33e8bfd1806149c26784e317d604bc7d341c3980e179c20e85750126122c1d5839917d2070c5f8823d17e623fc3c885cd0b9e168c33e8bfd18060d646fc41c3855e3aac6fb8efd000e070a1ccc3af0f710d661d78359180e122c24f8be911a215d42718beb07322fd460083fb088e2ffa1ccc23704722fc45fc8181055e0e62223c5e70de2111c26381548733070c72e859286b3093c603410987a21a943b2804f02122fb4038841b0a56080a18bc41b1f190946084804e849f10745ff41c1924e149a0a0c31b085608a40a08bfd09c61e320a0c42b0452300418d80f3095e050437941138aee301202dc09f0129000606b805503822ffc20c841b083a2ff46018c0700d21eb41cc800117e901565ff811301ae106420e8bfd180e01a41ad87ad0d76016c322858500aa224a0e0c12105822fc45bd80d701ca0a7420b8c0114de29b409082c505762ffc1e6804f121a1a942ba8e750381016e20b8069083610746018c0706b60ecc02d810a84430d642bc420d883a301a101c5eb089105f6107824e82f7138c6fc415d82f606045f9823f040a08341288bfe8157391c0be8e3b02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x7406d82c90002191c003808d14de29b424d80fd18020ddc1da83bd008900765fa8001000e022c01e8b7b14de29b406b849b0942127c6008191180607440148575180e301421181090bc61d442e7867d068e2fe2000cbff002e038c06e8001053a001c046803d14de29b400e8bf5014204840ec82c505762fc448685751dc5007601e8b7b18020f3400b80e301ba00040728007011a09240518171009e1abc3b682a50a5602d2003cbff015a00f45bd800717f600b41e18f94800f02b41a98eab009a2fcc0338bff00b602dc00383b5045202541d98bf90482070a003c0b71dfa2ffc056805b003a2fc42168c070bce001c1db8575016602ac5fc4007815a00745f88e7b1cb6024c0268bf3091601445fc83471ce60a74181831b037a2fac00380b10261014605686c50f2610ac6018bff085a301c33e813b180101365ff80ad00b600745f8803d16f63e0475585751de601345fd8353016e172402840b7807a2dec00e8bf1077a002a026c02d07860132059c0ad003a2fc401e8b7b002e391c7718003053a0abc74680cd17d102b65ff833b180600745f8803d16f601544a78bf9083a10646038bfd00d2042a02ac017015a015406e40ad802e00040718055893e03ca00ec055015a0914603805b17fe08f45f9803d16f630141e780b303962fbc219801c80ab02b41228c0700b62ffc2f3841d047a2fcc1218bf9011e00f45bd8017077a02cc5f78187180a015460180650aea0eac0e780e3025e2fa202ac03d16f6005c0d18eb5004a1d9402a40b38056013435286ad1dee1a640fc817d0b7a3ad200ec187007a2dec0568093011e005c5fe801d043e2fec02180af86a6008a056cbff00b630143dd85eb012a105c71c405b97ea301401e8b7b00b615d4057805b0f7615dc2208c0680b7016c60387bb007a2dec0598bf1016e3d8404a8bf3047238bc5fc86fd1cea3d4c3c786a5015a00f40878b7a8167032c02d8c070f7602cc7f940cd81ca036a059c417002e10ac1d68bff180602cc01281c71bcd02ce01e8b7b01662ffa065c03d16f6032c057cbf1015e2ffa065c05b180e1eec05b8f61012a2fcc11c8e2f17f21bf473a8f530f1e1a9401e8b7b073200f45bd80ad809e03940568072816f00f45bd842517fe0f9c5fe405b8f76110202ac02306a60d6c5fd8bfd0782111201ec03d17ea01540b18c0680ab30143dd803d17ea015402d841703b62fc40f083eb17dd015601e8bf503b62fc4602823b046a301c5f98577059500f601e8bfe80a31fdc603403d980a17ac01e8bed002e01445f480b704a61c743b68c010796080c3de8c03093e038c02a80dc80a302dc600803d17da30142f583cb062e300c028869708322ff412682a2816f00f45f68537180102be0328c030836074c5f7802b015e10b46038c0501670f3c2f0804d0d5e1db44a6406588560194057c7bb0165019660083cd085629bc5368bf5016e0eec24f849d17d201cc02786a51de63a4406580af17d6019404a8045808a3012065c2451d4e301a05bc35317f600b41ad8bfd18020f3428785eb180902ce0598ff2816b149460140b381422fb4059810702b902ce6028bff03b20f3c0278ef31d4e0d2c60340458166005c5fa804517ee02d407287fd00e502d60ea8bef0d5a1a6405b8be9058202d205bc6a503aa2fbc35686991d2202345378a6d016a0a7416182b901a2122c48640b59b6e092c5f9404581661aac39b804501160b7408685d7053a0fa2059cb5917de07545fb810d009d002e00b8ef31dfa013c0a980e5001601ca056c01701ba036c245849f053a300c33e8f970a2a04f418184cf1c4a2faa00ec6a50f760254122826f180d005e06580cd016e02b45f88585180e301447f8699002e2fe4089813f17e9005e05b8a6d14de03340568bf101662fac73d8e5b0396161c2c080cb053a029400f8011002e00741a4830304fe11e41bb846d026202c46fc852706b102ce05980b506ed02b60568be901960abc5fc80cd0aea02dc0ba823f1f022fca079cbff0836300a05bc41701960a740568be917fe106420e8bfd180e02dc5f882af019f1b645fc40cd97fe007c06783bb015a03cc5bd8073076a0ef42458be9014a077406640f3803e033c1dd8c01076a0ef424580ad17d2029401e83d5041e2fb46028bfb0a6e05040668c070dae058c3b68bf505460a82067c0ad17d2029420b80cf1ffa034e0958be8819f02b45f4842b022a300a065c0ad17d2029406584170856300c08a8df681972ffc06580ad17d2034c6018c0100a2033c5bd4051807a01440798bec819f007c06583b3180202b40678deb00e60f34355804e81a7007c06583b3091602b45f480a5083637da065c0ad077a032c6f586ab01a62dec039804e816f02b400e841d0836301c601802904fa05ec1b080b681a7032c36b876d077a00f41ea8bed17fe2fec600853705420a8c5fa80d302c608320a9c04d000606f2067c0ad17d202942458073019d032e0568be9014a032c095c20f03ad034e0568be9014a007c0958237046a2fc45f980d31d5504ae0568be9014a005c04a805b01422dec5f680ef0e35044e056817f17d1034e74d8efd01a61b047dc40b18856109460184d117f902be0e883bb053a122c2c940ad814a007c0568beb02260604603824704822fe45f98305015e0fec601815317fa165c20f8690815f) (ReplayFast.packedGroup 6 0xbfe0ee88471f6a0022073c2ff0b5617bc2e880e6860b0b8c42b40af8dd602bc3da411785f2189c290832f0c2e045a181c2e111d10bfe2cc86f6842b14a42c44161807205820f5c21503d50bce02e83d685df15441a987da85d309841d0423388d208ca128c5450f09010e02180c2835706dc0d58022849715bc2b9861904950366217823f0a7d010e12885ab0f96010c2fb85ef0f76015400f8315053e02742d5846901b210d428d818285cb0ea404a42cf90321d9a021c04304a21f2c2d585ef01ce05e627a842f0a75039e2d587bb0bee098418a8094808709440a887cb04a2192400282cf0c8a20742a881cd01ce0dfc3ed88c50b5617dc47e881d008615441d886230f7605e447a825502fd073e32285d3039e162216ac09d0bdd08ce323823282f316ac2fc81790ad90b3e33f82ce832f154c0cb42cf93ca16544c242c1810e16b4160817e846b198c11a42cd8106021438580150139094612886f685970f6c01c83d68593198c0ed42c785ce0b1c215842d0dc509462c6825101e10b1604385ad05fe05fa161c0870a3a0b062db8538857f382c3bf42bb89da19d215cc2a305ad0ade19f8094855f0f7c4c442a384e20afc14a42a189f6120c27d8db9072212220d2c6b1034a14ea149c7bb04df16b43e680cd0ae1094613783ab04a209be33f829284a3030c32482510dd6030c1d487cb0542192413782af029d09be15182dd01861f2c3e783a9054209bc157867f135221844dc89dd117e222c067819f0cf60762137c0c30f961f3c1d482a1004e1eec15684e10cfe26a443089b913ba09bc01f8954856313e41568542855f20ac152c3dd0a4d0a8e06183a9004e1eec151880112810a062e082808547017404a42a1804e1eec179805f12820a7e1d48261012909460e6864504e20bb4128827d05a50a4e4c2859913b9094e22f825284ff014c0f6427d804e0d12034c2f300d109be13482e5100d08e61d380948007191411c823b0005010613e804084a7189433087ff0bc90946364803d064e189c13c86630f7619140e682d7002203f4189424f8cfe2252126c1b31005092e3378486848b08244c1411784ee045a0c8c5170321045e0b682190c16019401c8116841319fc4c2402b89ee00aa0c5c18b0411090e0fa874a82f724f40bd86b2848307d4142423f811a05ca00ec4fd003a21dc35980430995083e198820e80b7186402d423d89fa0c4204dc09b0105076e31381da846b182c01f402b8b6600aa118c26b063108a638c82b084471c8c3438978843f058c10f807c813313dc2d687cd0a860c7c04c86bd02c6087e00a8de2841f16cc03d8230841b27e41748a0284170dd44b942058b5a374200ec69d0039080e26180bb02e907f630e86b283f30d9417b41e7865e20cc30e829483bb16bc01541db864e01920ecc0bb08f5075e33f887083ab0de41a241cb90c226a44cb89dd13d6222c05d87de838f16bc2f841c388aa266a0e0c6610c3e06fe23681be809b05b427c804c837f11ac01141bd8cfe153a0d7c4ed1111068e03386ce832f231c6eb419188ca128a0c3c32d035a0a6a0c0c66f062105fe27b85f70822026c0b1417d85da14b20bdc61d08c2118c407801c82eb0dd426d805082c71044349840a82bb19cc338803082b304044274153801e1f920a8c25d074105063f38657018904fe0d381af004504f60b985428277117424c41378cae1c22098c6570f9104be28b87cc825704e4275412188aa1434247403f8aba00fa076c5ad01d9045627a8488822709f4451410f84e6140a008c0110f01042e33084d8821321e4351410786a60d7424340498a8e1634254804881e70e3c2fc8619106501260248e0281df0b1c1eb40eb84d6065a071c7d50905037631284cc809301243ba40db86ca2072069c8ef12420b844f640d181d627c2067c9a9017e222a066c83d0bed032e06482b6816f04dc36f40b591b20a4a059c26b0f8902c60cf87990e4221bc2b2400380061622057c0bf0e0902b61ba89308157146c2a040a385f213d4050c4830113187423084631289012e2d3804b061101ce3f888cb063901c607e83b680d3190c0e68e230e52035c480861d0c2e182430d84a31c5610ac1d78095117608e4029803b03cd01962d68dbc80b71174230815080ab130440f82cd06fa2292028c3750ac5013e13882ef05a90136198815a807700ec08e404584e20bbc3a0403d865a06b40ac402d80d2091412b402b8c4e10ea014c3831025009617c84e8803b0cbc14c401783ea20d2003c123053d000e30d860d05a500060008007007a2dec001801d004a01c420e8017180e2fc44a780ce804b00f401280a3000d009600e800300022fa4003803d16f602841278bff17da301c00b80ef17e21b647e48bf8803b000c14e801d17e200045f4803d16f601cc72c401d97fe005e01e8b7b083610746018c070b0a0192005c2730d51000e005800317e200f45bd8e8d004a00b40158bfb002e2fba001c001007a2dec039800117d2001c046803d16f63ad47558e8d0cca1a9477e80030916013c0df83bd0aea0ee200bc187000e022400b80ae8017034c000c00100aa3ad2000c6a5000e00040508bed17fe00f45bd8c01079a0942000cc01007a2dec00083d118090006000849f1806300401e8b7b17ea00745f8800b0ed22ffc20d852b0549007601e8b7b002e)) (q (ReplayFast.packedGroup 6 0x1f2c1608108812f1bdc006817b0546011c01f81030c5e039c32a82290fa61e6439d87af086e0d940c285ad08020f6426b828502ce171404b418584ea265a084c67f132d00363fa8047001a1bdc073862f0caa1f4c3cc843706ca04ec3e540a58746218a006c0a5123e0294517810901ce040c0f380a5030a19543e8877b001a0ca43b986b4830b0b8c42d4109814a003448f88ed0212039c31782670caa0d643e940e9846e0742052c31b0d0a221400680a505ba04240ea82e30206213c450885910a2113c3e7854d105e061418281b501d21b241b28231108906162a6844f00920dd41b2884d059203b442283d90485029633f89b901ce221432a800d0c921bfc33f80a510c103a62d58dc4814b1f443bd80c90d6900363248ee1001a0c6c023c67f05c6218201bc54d006d003600680e7060219240f180c50b5603a41db40378fd215ea006c31b01ce0c040f386550fa61e64052819d008e082437b843706ca039c18081e70caa1f443bd87d70f4a1f4c3d787990cfe1a1434381fb086e1c541a78037001a278416f82fe801b15240c2885d136a0d9c2be81bb001906162a4887705be0614458898901da0b241ec8241128d06161b3857d03760034160884c801b0324249849508b211540068510808f039c0f386550fa21f5c3d287590fa61e640c28365086e25ec42b89af13aa23a42a68367082a15f41e9845908ae06ec0238e7e830b039c0f38655033a13d43e98721044615240c281eb11d6220c16c88588447275412588e8830b039c0f38655033a13d43e987210a9206140f588eb080a22da0f5c7d70f4a0c242af857a830b039c3cc81fb033615243d78185069506763e8877b0fa61e64343864904461d4c42a89ad086e1c540648365131a124c226868e814b079c32a87d30f3202940ce8365086e1bda0cec49908c204b441540a58fae1e943e987af0e421e6434381e70c921a243a98855135a272c0fd8549086e03241b3803705860d944c6836b10ee1bbc16c86ed03d622d40ce806d059a304406f80a51cfd092e2a6830883c70e241eb824b03c636220f5c2c303d50d9e2a685c70af508066dc820103310c263e8886b08290bfe4c782c901da025c23842df8b5e097431284f503fe0d0c17f85f281e703cc18441978aa2065a08bc409022d000e11b8002824318cc09041cb927a072a16cc2df05b10d86483848286b3268c145885a830b083c2d28184869f0d9c2a585628603040c151c649060204240738d8883b71f4c3e881d78a92113c2d8863e8207040c0bdc7cf0185040e0818649036a231406241038206030c138864505da073416982d7054609f2081c17b01861f2c0eb81db0526082407383970c921bfc37b84bf0205076e02f83d7074a076c149839e83b70be400781b302ba0a6a0bdc0c30f9605ec1ac866303b60d843e580c306b2198c0ed817b01ce0eac1a7820886b305ec06187cb06b20d8404385b7110a192433f86ff0dee3b8418d89b902ce25542278549129209ac388436181ce19241f7867f0dfe1bdc77089b9132e113c484435987560d64043821706bb1b9c2e8880086b30824073834f8c9219fc37f86f7063621844cb84bf0c5e0b8c114434b8cfe039c1a788850c92082437b8ee1132e21842a4834b07f10d3e33f8209099212cc433417b8f9608ac0bd427584ea22b20bdc17b047d0d2e171882486930b044cb423f89ea13841ee853b047e149a0eac92105c62172047c08f03a90a8e19382a28387070c4cc433f85f21ae219dc9af08f6267a192c2e707460e7a112c2250a110c7617c840e86330c9c4a843178952113c27940f7996603dc5e340e78c92039c06241c784ba071a185c38b09110b2e30587c885630f5c1d2839e83d709742d7832d108e36dc0d681ea81cf1f3c07342998bae07ba0f3c62b062d039e07381e7040f16ac2f7842d0305079e073867f0dee16344f241d98b861c2a0a2c4650fc61392073c0e7028a1eec0ec87ca83970cbc0f3829507160dec431416782ce22fa0a5c1cb0366052a0ecc02707520ac20e5c32f0535052e19786b8828b051449d86490f6a1f2c0a280e70c920764331840f03b60be40eb83ab029e19fc4308819132e277419382731352072c05d8375033611fc127877910721b940a541d98c9a039c0138207028a010c327867f12aa277449288bf13d609ac2a481f50532076418c82cb103230b20ecc8610086249431789a9075626e40ec844f06150a6617c8d5484eb250c00b8990849f09d414c407d802a01f20a2c6e901ce0514462819b103a0d941f18649063a0b8432680af815e1bfa0a2c1450c921f240ebc3dd10561a7c359403b807606e20a2c7f50dd2051419281d700860cec127826705c219fc446834f1131075e0a2824f033e075a19dc67f10e9051619d82e1064a051432680bf0cfe1c144ee8375132d051605f82e10f061c9c3bb847b01ce193413382e10cfe05142b083ab14590cee192833b0086193405f867f126e24fc3ef892a8677010c33f889f033e24da192c0e706320c92199c8af033e267a192c6490dfe19243da831d0c921bac1708783017e1c9c3bb847b01ce0eac43f431d80860c6e33f8924863314742298df8848709ac12143178c5a18bc49643138a2e20aa184c5ab071e1b9c6e888fd1181039e10480e70b2a03c20a5c1230295039e10480e70185) (ReplayFast.packedGroup 6 0xe5c0c38244832300344ed4187801a1edc0748085028204341a1817381da059e61a80f98f6a22f4036899481ef1afc4d440e983660a6a068c1f101d207b2057cd911aba034407680af01eb0dbc1b98a1281db0dc41b98a0c805f103c32f819d005e217c07d802f853606d40768141018a0a6c1a1802f002200343db80a500ba07840b98154805f03b40a080c5053606cc1a1802f075600340b387b70cde02940f085f68023004406f40a581ea03e407b402f852a00bc00880a501bd061602e814582e61382082c25d0b5e1fb2076c141028a0414076809f02aa059632f80c4828b0a543088e13053606cc0da81450cba056e0698244828f198415d4145828204360fe829481eb32ec5e780f51af903e607c810d1739050632f87c8827709ac0fa85c5009504be44d84e6820b041414d40f3803e08ca069c0f301a60f441e283cb17a103ce06980f3078e0efc5f140f397aa0f346d140ed91b60a6a037cccd00de2e8a069c0d301da0f041e18be681db2f841e48db281bb1e1c2f740db8b5621a2069cda51b420f3c5e940d1944a0dbc50c40bb84e2191415c40af92b607d446140ad86e6136c24840a986e615a43a140998c8e035c0c8406782ca150a031c7cd1d6203b2012c4990d3e20aa006c31b001a3b7a00cc5ad01a50036054800d004a018c00c80670f9602b4061807d89ee189c2d68571025e1f3404c834302e219d428d831f00fa2352056c0630f96006416480c280cf018c033800c8153003405480198186018c012800d01ce0064068835f015a088c05d8649097202bc31786490caa1f4c3908228815b003403180d10c9202b2068c01900c616b4012800d01ce034407980d389ee15c409787cd02e2087c18f40d18032018c00680e7006e03ca00cc151003102b61118004803300940a080630b5a0034073864900321f2c2b887cd02e2146c12f85f3034608b40cd867f0dee1bac068883a80cf192401b87c880c7030c01287cb001a018c08b81450456039c11b80ac80c7030c01287cb03b20514069862f01ce192403180670cfe1bfc06888f30e120b3c3da899704ce1e0c22883df0e4a1c7c3af869b080e036c092406781ce1f2c0698063042601da031c6490cfe03440ea40198b5e019c031801881a7192406280e7001a00943e580dd02a2192406980c50c9219fc0ad8185015b19fc32486ff13ba1d9c4cb870911e20dd422883df0f2e1e7c0568e0f0ec2051c45340d38c9219fc0ad86850f9e23bc06989a50276221c38987a080330064117414589da145c0a2415b82da13e429e86ff13ba265c2808517097a1c2209dc9a513b223c44c9411986e2082a06ec7cb004a192409d80c510560c4c2d783f309ea18940a080dd03fe0d0c00440f38c921a1c3a986ed116a065420940af8d0e065204bc16d09f20cbc10c809702b502a617c8186812f00e408c403782da15c2012c0c3004a003411b86490cfe034401b40778b56207c0548322806f00943e581d9001a039c0a880970c5e192407980770caa1f4c3eb87210f4a02bc0dd87af04da16ac0e1803703c623342ff82670582237a01bc0371341070e4b988dd04ce078a057c81d118a0d940cd80ae81e716ac16382e9062a0ea41098094812f00942d587cb08b602a440f8323101a202425980250152039c0ec87cb02a203cc0428096837706ec4cc40478b56011a0ddc1eb11c5009601286f6816701f420640258cfe009405989b90ca20034073844f03ce1dc40e88208816709043fa40258dee09040dd862f01ce15243428025134a26d40ee844f0fa61f44059831903ad009600681d90f9606ec12080250cfe18bc07387f503861f4c32a84a91371070e33f85490f321ebc0288348804b1a1431780e7065a00944d289b503b60772012c62f01ce070c3e98655004a01da0e1c18503860cb42a480e70f321f140fd82650961070e14681c2848306ec3e5862f001a039c27a8483091211341b28243049609ac12088110145092e16e87030ff6028a121c6f70c5e13d4244867f06ca039c32484370f2e1e7470787d70caa14cc1ee802909ea120c226882b0a021c2412182af09a5090e38481f7132d06ee00680e70c92090c0dd82e106060cdc47181e7089e12a43b888dd03a30d9417341bb848607640dd88e91102267c12580bf0e4e1ddc19d41bb81ce090c32481bb03a21bac2a4826706a20c5c19941bb8d0a1924375854903760c5c3e789b4849723a44408783133d090e3e584f50c5e039c32486b3091211341b2824304821bda121c2670dd509062a48864846f0d5c0da861b11ed009602f80248463023407742298dfe1bbc3c186ec84470e1417341eb8f0621ea0f3c4b30ec5078e136844f1c0609443e241dd8caa12a447d41d9801a05ac3e541bb8f9e2692006c0fb037603ec00684b70cfe1f2c11589b883ab19fc32486eb0dee104c45f41d191c622c420989ae8377003426187f4833b1f3c06241858cc213b40ee40bb8b56085c023c17f0dce021c18a826104ad003618d8edf0186011c151800d036a23041b2810302a2061407380bb0cfe1d9c162881907b6311a05dc62f0c921bfc37788a101760b8c302847e830b05440da80a9060e021407380978cfe0b3c62340478c92031400685ab067a0a8a006c0c30dee025c0bd800d01ce011a0b3c1d90279011e31780470a92195411487d30f5e))) (q (q (ReplayFast.packedGroup 6 0xba022c4ad001d00e616380c4805f00bc0408011001e09c43138e1f061a19cc0d481b3018a01940338045057a0b5c01c81c0808b00440078e1f061a020401780c500ce0194339860f011e0114168408f8c1e00440078081005e387c33983450126028400f83f509ca023c29240a18c1e19cc09c812f011f01940624057868a091c2f780c4808b0684097403983420d8a017c011001e12b40088081005e00ce313800f04e2042c23286611c3e0c3433981a9036a0afc29a812a805f00440078081005e093470f830d0ce219cc0d480c500ce1eb401984eb0256068402b87dd05a100ce0df808f098900be0198011001e00f40228039015e0e5c0b7830d0ff200ba019c08102860044019800e8103004400784ad01a20114008800f0146191c01e82710c4e387c1868669035206d43fc80a113b60afc040822108ce02d405240d18022003c02780a2816b0a0c37f40a38022003c2858011001e00f418681b51c3e19c402280c5014602d403287c8816b1fe41cb80af094a0292057c0db041902967708709132a0f7c07c8c3a814700440078045007a00cc050c82d0fd620143f78821024e20a2044c18504620512022c045007a002a022c045007306d401c40458206004420780448103189c70f830d0cd20afc4074033811200ca022c0c3008a16b43e585ef058a060c2ef84290e6101ce130886c808b002c0088045009e01ca004ce61001101ce0058011008a14b43248073047e1f22039c0450c921f2410980a2809f11740194045801605f402240278cfe009a022c00b00e6010c02286490f6a1bdc33f86ff024a265c1018860808b01140e4804e80e7002c0be800b0086192403982090dee19fc03ec6ff1dc2079c4dc40738186002c3e580111c3e0196338867300c9019e0e987a280cb17bc16380d90305013e1a2804e80af03542dd404b9216265a01cc00b00220c32019c6a71c3d00b64dc84a91351009e43084c31351005e3d6840a80230bb4005c017001e0bec0058065002206d447b8545127600343db88bd13c627a449189f10276254a00bc7cf00c90046007800b00220bec040401180ca1f3c00782fb001a276c45e89230016254c13589f10c6a0be442f80670686019416e862713d2005c2a481f50e7a1cfc025872f0f521ecc2db85c501d6113414289e3136e0f643218009010e08ac1d5818b132a0e5c08c8d588017015c013800b04e60c9c0398093002200b4127400b801e019400581df0be9009e007866300ca0bec313807d059601f403283790c4e00cc28c80270ba617442f682ad02a9009e032837900721c2c1d48027012900e6032807d006613e400782fb1276003417c8039075e041c0b7803f13b501f603287cf00ca09cc19380a10ba601f43f040a180ca003c17c870b00ce17bc045c66f027901f6143800a80cf003c17d87c880cb003c17d80c480af06b4005405186ea1f040284039801609cc1938379101e04cc21f4017801a27a449188bd002e254a016c2870fc100ae1c38056803710bc29340118126041436d400f802219c40b280390036017c00781b5118a019a007c0110ce6006c01c805f005605940a0815d001e085c0ca81c2803700e40b2823702ca006c01680110ce2018e08885ee805b006c0088327065e0cb40b2803900ca050432f8081048a0d0c03e8397005a3c1c00680db0322068c6c9402d872e056a00dc011064e0cbc1a18165007201940a0865f065a0204045801b1e0e19c401686bb02fd00b600682450686036c1cb816680370044193834302ca00e403281410cbe020404586690ce2189c016829101ba028400d83ad016900b6008832702ca01940a0865f065e0cb4040867107ee07b40318087005a05fa031c00d048a0d0c06d839700c6059a050c58701fa0372045c32d064e0034122832f00fa036c1cb8d911b260f2c6c74081801a1eda033c81f01a1019601c816500ca197c3e48217014501960b28065002219cc2448153014101960da88f70c360a5a031c3f7010500e60088165065e19cc338814100ce17da015c30f01c6047200ec9810d022612008c02b021e00ac0a0862702ca0d0c04580110b5a019410b81470012052c1aa806280230a6c0da81ad028200ac0b281170116004427c818903660d0c006801d0cbe072c3db808100720a5445482771c4a217c05281e10a76138c0a780e8810300ac0a084f9003a22441d2814a803b05040158165053606d40d681170116062432f8343001a1edc00e8080811705040b2829302820a6c0158295036606b427c861d04ee043471288a881030e5c122816f015d00e611280810072022a086c4f9067205a41ad814a820b024c1a340f58a8e15ec28285648117022c14c40e9868603a46b68c3904223572076c23b04c503a61a183351b2e367c61c83ff1159016602c8171023d00be07c8c3c805700bc18e802a816b20040f740858cfe260a015c085035a02d404284dd0c2e1f240158085035a041406240db81da03d4511408582ca197c04281b501b502160b28141068600bc0748627010a085c03285ad067e1984004800d07da09543db8f070ccd021601780e9028204340b28187038609141cb8085068600340c887b702e5070e19282c683771bdc4ed41a38b32163c0768c35142a233c0368896830f00bc0a0810d01d2061c0cac05f0561061e0a0810d0322) (ReplayFast.packedGroup 6 0xe6000800380061bda011c0c300010016040800185ba00f400280010072027a000c005007a01042d58073000217dc12c823880130e04029802306a615aa002c03d05ba01042d580050042002402a4005807a01042d5800100aa17bc00f809c800300f4020804500ca12b40028047000a020c45e89950f6a153c0004045807a019403b804185ba011201ec003095a276a000c06d0001002600f86230c8a0ea436381cd0aa20fd40048112807306dc1d787f3036206aa010c645103a0734177400f8dfe3b8401c89948007002c001800f0027004c0ab400f801e004e3208738801f0084007800b0006004c4d387c9018a27a40d789c508a21f3c45e86eb033e217c05e803904de240a01cc079017500de40086e6806b01741184021801e002c0018021018a004c3e487cf117a269c4db89e313d218dc2a3844f0dd6067c42f814f02ee02f43b787df0b6a240c4a9807505890086007800b000603144f481cd0026269c4db844f0f920b7425d863300422714286803512a601fc06386eb10be053c1a68176806b002c25d850d0c661524227803512061b9c043825d0b6e22f40fa86eb03262522010c1cd0c8a19842768281004217442e98345056e09e403f826111a61f1c373866b06c6044a010c4ed0c8a021c2c486030f8e0d8a009c7c90456004c13c800f0016000c4db87c909ea189425d8633006e278c2a380c503fe22f44f485c50042271404d89030dd602b40cf80390d41008600584bb0b8a13d431281ff0c661bac0cf80390d4202b401080888073163c07a4037800609e433182dd0c8a073428986190d65004e3e48003001e004c00589b713c6151c4a984bb13d2171401b89c50a1a115404d89030dd602b4134885f0d4212d42ed4037801627a406284bb0b8a151c4a984f508be00dc0fa89490dd621043d8401385ba000c00980c4806b0f7c01a82690dd500de3e788bc80270734322827d0501000e001800f0bd22052001c0650bd2004c2ae82dd006e000c01c4037806e1f3c0204039871a00e2001c00b01b2028c17380030a6100de2f4800b0dd60b74007801300ca010402585e90aba013c4f188bd0a8e067c01b80d7013200f438480af08a2159c3cf877708fa02fc473811a806f278c4db8049006e021201ec00b007a0062027c5e90dfd012e2f4800b01a2012c375855d015e269c77089b7117a067c053879f0eee1d0c4c1404b86ba021a024ca0b1462292401bc58f0151005e50e83751451004e01b82dd008208f402482a1002600ac06d80170d65012616e80370082012c27a822b009216bc12e83dd05fa05e42f9404b80be20ac270817110861a52024c0370c4a0b741158049039a012c30786150c3a01c2025c6b3006d01262ae800b09ea1acc244846100b609fc1cd40418bd2031200bc1a7038a080400b40378bd21f2200bc1c5033239cc262400f8426002c040800b0ca20b740bd800f0f96010c2ae8017013200dc0688649018a006406740378cfe192437586ff117e1c2401b819f009500f601580d700b205b4055875d00a606e404a81c90e52240473b81e8805709ec0e28740802f17f470d804f0c8e08ac02b82530079003e005865101ba03540bd80430f96005c0158209058e003c1b280a0805700ac3e580170cfe0dcc02489e4805719fc06e89a8802f035406e82dd000601f2007c4f7002e06043d685710a76103400786d48007017c4a080030c8a0734020829300560ea42ec821481c718a410e40dd81aa05ec32487cb047a031406dc5ad09f615c43e6817102c6109c15240d58016036c0bd8651008619fc32486ff0dd622fc4cb89b906ea380c0cf80d4809301244dc407d808601f2050c70d05e202843df85fa81b7002c3e584f502f6157416e80db01ba015c071830b064606340618543058e05c40e782e481c713d402d848881bb13d40b68161094d036e3e5815d0185036632281cd00820e9409f80a281ab19243ba879d03f63b82068c1cd0e52240448c806880fb192433f807d0411033e324867f019e265a060c7ad080102d612486e6815b0e0c08a405b8f861d5a02bc05700b61bda04dc50d0805016e08487cb016a003404d80c104560b7432480c500b6028c163405b815a016c35940ad8a5e20aa04dc0c10cfe02d416e800d0086192432880d1039a026c104800b0dfe023c0568ee081a3002c00680430c92033e37f89e50a8e023c0ba40c18cfe02d4324800b097502ee1ba847c816b0424005800d0176010c324867f016a189437480c50f921d9c27a81ff117e03042fd879f0ec20f74368870907be3b82060c64906ca009205ac00d008619fc0bd80b48177003437480430cfe25544f58269127205ec45f402585ee00943e440b591e622fc4d4808f06ea196a052c00b0dd1028e0e6809b80be07b2041c09b0106170c2fa40a18d0a030470189b4813f231440d81cd10e607b404f80ec80af015c46280c2812719fc016408f819e23ca040c6490729015e3248207018900f622e864701ae148a019c0d7032d005609188f8802301b41ef83e0801f0054096400b8066003c37d800f001619141388011039a0b4c05d867100ad003e00584ad001e05f4005400f818a002c01e800f058a1f22017c77d0925003e008800f02fa00ba033c42b01dd019625687c8808b120406240338022103a017c011081e004404080450066)) (q (ReplayFast.packedGroup 6 0x3602c8ee10026008c00381bb0f6a1bac05c80630189001e00c8001001e00a4024802b00ae01743e48053001a00cc00380230efa00740908030801b1f24029800100ba09a402b800f009200ac01481bb00b208f40cf80230512007438f877b0242003401683650d1d00b602e8059033e00b2019c4fd06c20132016c2690011005e22786330d35003e062803d0016009c02b86eb002e017400780510f92113c3198033037600b43b785b50a923b82016c7c9001e01440168e0300721ed200bc027033a005c015844f00b2002c375803d0f9200cc0dd8001033e012c2ad805f08f900f601387c9006606ec1ba829300b500e62558060805b02fc0384017818a003e007806f0f91005602287c88013155c770400180021f22001c0bd001100060008043000500060058043037601540298073033e265c27c802d06563b8400089a9002e205c05e83110045000627c8ee1047a00dc01188170aae00043008115002a16a2001c4f9005a0cac01c806b007a1874001806d07e2234201ec06b031d00e602d80390376003c02840399dc20f7c0dd802d007e01cc24582db0f121e6c03a86eb007a00e40538037029d01d60dd819f0d6e029c01b86fe808700b4021407380b200b601687c880e3113c23e406f806606ea000c00d000100462a48059007a016c00887b480d3003403484828077002c475400980760bac004401d896a0072001c4e7000501b6275800280d704d4001406989de000a032c23d0025011e023801c80c7067c40b803b06ca1c94102843900d602d410d405f8ace1de42ff8320801f1f2400580c5035e000c02f86eb00c60a4c11586ff08a2003a031c22b0dfe02f405f802302d61ed2030c16b0045017e06287cf00b200f60cf8018800f1c8439d80068003000401e40178002005a007c001001d0176000895280b700044ca4059800222f202bc00113e1015600089048087000403a836913b500962c7801c80031f2c06180330001003622f800280031bdc06187cf000202940cf87d88003002c00680250fa61c843cc8043000219242b285ff05121baa016c4f9005a0312029c16b002500ee0cf828e805700ec015804f90a20404028403b9372014402789b5095a245400588e300a616b402a89af0d0626b40108707003a22c40cf84050e4a1e74497803a80a71d1c4c48053009e26d402b87cf1161015e02886cd00aa26bc02889b10a8e12b448a84050e4a1c7c3ce8415001211341b2837500ad00c600186610061015e24c802680ab01441f2804f1369001e154819b000d014e00588e280a321fc4db404f8d0226e200fc01f046900c600f8934805b007c0ff401b8c76032a001c709020204dc016891710a626ac064801b003a12d438486cd000500b6256870880371c2432b8709003600c44e3401b805a015400d816b10a5006e384865f01ca1c2402a89ab0d9a26f44e382f5122e0384064804f00361b4c010401b8036019a027c9bf138616fc2c585d5199d006e00d86e080771b344d8403786ca0452016c02d009e04044e2402d90a6271c384802d137a00c61f286dc805b21f400588e5017200b445980550e121b344df802b01ca067c05b828f13861c9c32b8777007626ac1a088c9028a009a016c9c70f9e1b72011c0fb10bd007e3dd86210cda1d6a00ec01d0d9a091200ec97d048a007c1f2801c803f002c4bd88dd130a1a044c0802d0a8e091425681010cae243c425802312ea0e4c11387250e3e007c3ce89330ace07e44bb402d930a1a044c088dd12f6067c3e788aa804f1d5400fc74d0f9e00cc00f89a7004e00ac0ac40278066267c457800b11c2067c00f89a7005a26842a3880b095a244c32b810104ce101431c8999109e1c9438f893301921e74395899b056a002449784ed01ee0d944b980311c1a19c43088831004d007e005899f005a26842c68649115e238400f80b105561f4c012402d8d9a1bfa013c2f30279009602180010c921f24013822b01c6009432a40278086000433f8649018a1f2401989dd1352015c32a8027005a12fc04c820900a611441d580f10a8e002c32487c9018a05ac4d4803313ba084c0478051132e0e9c01b4057800219fc4d48649042618ac32580e313ca002c375805700d2218202bc0bd029101564e386831375014e02784ad147d013e3248708809706f40474049845604c201ec0b90ab200f2023c4f101a5011601980c4804b009443f404182e21382012c4b301261f2c07386490cfe08240568ee1018a00944cb803310560d9437b8501086e1e5c70781f707ba1c2201ec3dd111d00862fb85ef0cbe1b340f28067004100ee01086e28073102404b4033806613b401c8542806700cc01e85ab00760244293403d8742146c3dd8800807723246ee40398b5600cc3dd80cc806716ac01085ee80570394011c6070027002c009400789fe0cc403d820f02be07cc00340218a7619bc18a81a50f7610c200fc001066d000e1de800309e20edc00f80df00dd006600586ea802700040944009833e0a9a002c6c30909000e1dc83b7011a0182000c003000217a410988148007002c00980018016000426a815100061354000815100790006002802100ca000416e80d100460e34079816b0056035c00c8057007600cc2d580088043001403282dd0046008402f82c71282210c14f4021804600e42d5802100c5) (ReplayFast.packedGroup 5 0xb003a009c0008005002a003c0088859123a089c01e4001801a00ac00380010a8e001400182670012003c00d84ab002d001e00e80010006003c0028007109e0024009854704ce003c00bc861002e1f3c38f8037105d004e006804e800f003400180050036001c0154001803a000c000800f000a003400988570056001c4cf40138042215a003c63904ce113c0648035005d000e00880011236006c008800f0aea0014009801906ca000c003401980121b9c13085ad0e0e003406082d50f5a02ca009c011001e0014003800306ea2442003c00900221f3c44e4003800620fa002c0070052004446b88f30c6a000447480230a8e009400285630a0a15ea003c6f511e60004474800f106e004400a800d001200640108013000e007c36c80e10b7232ea014c01d0dea0004474802706ea237c1498008800300040044023802a00ea004c00f001210f2010c01d004e12ac01540098012002c38740198016004446b80c90055002600880190012008a00dc01d004d0066004801112490026133801d004e00cc01e40078bde1b4c0048018800b00142ba80110f15001600580050b8a23b2002c00d003600b40038577004218c4133800d00561df42a388490e3e00e443283650cee123c23b8005004d00860038577007e00b42df85b70c62099c2a387c5089a008401386b30d0622d40e389ce80431c8413386310a8e1f1401c847508e60db200dc02b08aa113c0348026800f00b42a382670c62001c018872d0f8a11340148027089e00f2003c02d007e151c133829d0b8a16fc31885b71e2e279c00d8027000e03fc01088b880370034015844f0f8a1cb400d81c7001e20ba01fc02d04ce18c401b819f0e4a1c7c3ce872b0a0e15dc33c8030805b171401689d6807b0034015402d8b7e171400089e6803b001c00e8482800700b4001401b805a006a01cc02d04b500de0168404806b00b41454033805a201a004c6e1001100c6159802d85ba0022014c0070905008e340892080030f940004005800a0002010c68b0001007636180008033000432b8066802b1b34000401380021b340108035011500462568000801b195c000400789ea1d24000865f009219bc2fb800d03ca001a006c0010cde17dc32f81e50019003e0808000801b0004706863d009219bc2f7842d01dd002632f8000800f0004706863d008d000600a819d0f92001c000805d001e01940dd805900161bac0cf82690376003c01b8008800f1f2400781bb006e001c770801100d1001e3e480c50e0e002c007800d000e13ec06285ad0f9a01040b1814d0d65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29125 : (runProg 6 (evenMask 217) (s29125,get4 s29125 0) p29125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h32 h64 h74 h79 h84 h96 h99 h104 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29125 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4396,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,Z5691,Z1054,Z1054⟩,⟨Z1931,(R (R Z6897 u74 74) u108 108),Z1931,Z1931⟩,(R u57 Z2947 57)⟩,⟨⟨Z296,(R (R Z4985 u32 32) u96 96),Z296,Z296⟩,⟨(R u121 Z1280 121),Z6068,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),(R (R Z7159 u74 74) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z560,(R (R Z5414 u117 117) u127 127),Z560,Z560⟩,⟨(R Z1443 u96 96),Z6390,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2401,(R Z7358 u108 108),Z2401,Z2401⟩,Z3506⟩,⟨⟨(R u1 Z823 1),(R (R Z5595 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6725,Z1746,Z1746⟩,⟨(R u99 Z2655 99),(R Z7754 u104 104),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R Z5767 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z6931,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5222 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1346,(R (R Z6152 u74 74) u104 104),Z1346,Z1346⟩,⟨(R u99 Z2235 99),Z7226,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3339⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R (R Z5440 u32 32) u96 96),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1497,Z6460,Z1497,Z1497⟩,⟨(R (R Z2450 u79 79) u127 127),Z7455,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3564⟩,⟨⟨(R Z885 u20 20),(R (R Z5612 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1764,(R Z6759 u104 104),Z1764,Z1764⟩,⟨(R Z2692 u20 20),(R (R Z7808 u104 104) u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4809 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R Z5839 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z7023 u108 108),Z2047,Z2047⟩,(R u121 Z3048 121)⟩,⟨⟨Z461,Z5260,Z461,Z461⟩,⟨Z1375,Z6240,Z1375,Z1375⟩,⟨Z2257,Z7271,Z2257,Z2257⟩,Z3386⟩,⟨⟨Z652,(R Z5507 u127 127),Z652,Z652⟩,⟨(R (R Z1600 u79 79) u96 96),Z6536,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7593 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3595⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5628 u32 32) u96 96) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1830,Z6812,Z1830,Z1830⟩,Z2831,Z3830⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z4837 u32 32) u96 96) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1227 84),Z5996,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),(R Z7056 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5342 u32 32) u96 96),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1398,Z6308,Z1398,Z1398⟩,⟨Z2334,Z7320,Z2334,Z2334⟩,Z3447⟩,⟨⟨(R Z704 u74 74),(R Z5562 u117 117),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R u65 Z1703 65),(R Z6660 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z7673 u104 104),Z2576,Z2576⟩,Z3677⟩,⟨⟨(R u84 Z1008 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1883,(R (R Z6874 u104 104) u108 108),Z1883,Z1883⟩,Z2884,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4424 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),(R Z5706 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1969,Z6904,Z1969,Z1969⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4989 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6096 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2188 u74 74) u108 108),Z7176,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z564,Z5423,Z564,Z564⟩,⟨(R (R Z1469 u30 30) u61 61),Z6408,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,(R Z7383 u104 104),Z2407,Z2407⟩,Z3522⟩,⟨⟨(R u65 Z843 65),(R (R Z5599 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R Z6732 u74 74),Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R (R Z7764 u108 108) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z5788 u127 127),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z6965,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z392 1),(R Z5231 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1351,Z6180,Z1351,Z1351⟩,⟨Z2245,(R Z7234 u108 108),Z2245,Z2245⟩,Z3353⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5459,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u126 Z1535 126),(R Z6480 u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z7495,Z2454,Z2454⟩,Z3570⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1797 99),Z6766,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7834 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4825 u127 127),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1182,(R Z5868 u127 127),Z1182,Z1182⟩,⟨(R Z2055 u8 8),(R Z7038 u74 74),(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3071⟩,⟨⟨Z503,Z5289,Z503,Z503⟩,⟨Z1381,Z6256,Z1381,Z1381⟩,⟨Z2262,(R Z7281 u116 116),Z2262,Z2262⟩,Z3413⟩,⟨⟨Z663,(R (R Z5513 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u127 127),Z6560,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),(R Z7619 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u84 Z948 84),(R (R Z5632 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,Z2839,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z6020,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R (R Z7064 u74 74) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3199 126)⟩,⟨⟨Z548,(R (R Z5346 u32 32) u96 96),Z548,Z548⟩,⟨(R Z1418 u20 20),(R Z6332 u104 104),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2345,(R Z7328 u108 108),Z2345,Z2345⟩,Z3470⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u32 32),Z5578,(R (R (R Z782 u8 8) u15 15) u32 32),(R (R (R Z782 u8 8) u15 15) u32 32)⟩,⟨Z1717,Z6672,Z1717,Z1717⟩,⟨(R (R Z2586 u54 54) u58 58),Z7691,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1895 u5 5),(R Z6884 u74 74),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u64 Z2896 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4448 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5731 u127 127),Z1079,Z1079⟩,⟨(R Z1974 u104 104),(R Z6915 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),(R Z5035 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1319,(R Z6112 u74 74),Z1319,Z1319⟩,⟨Z2212,Z7187,Z2212,Z2212⟩,Z3320⟩,⟨⟨Z578,(R (R Z5432 u32 32) u96 96),Z578,Z578⟩,⟨Z1474,Z6428,Z1474,Z1474⟩,⟨(R Z2425 u15 15),Z7387,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z6747 u74 74),Z1756,Z1756⟩,⟨Z2671,(R Z7772 u108 108),Z2671,Z2671⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4780 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5816 u127 127),Z1127,Z1127⟩,⟨Z2031,Z6995,Z2031,Z2031⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z5238 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z6196,Z1359,Z1359⟩,⟨Z2249,Z7247,Z2249,Z2249⟩,Z3372⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5484 u117 117),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1546 126),Z6496,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z7540,Z2463,Z2463⟩,Z3579⟩,⟨⟨(R u84 Z903 84),(R (R Z5620 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1808 99),Z6771,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 Z2815 126),(R Z7839 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4829 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),Z5964,(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨(R u57 Z2089 57),(R Z7042 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3090 64)⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z5307 u117 117),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1388,(R Z6276 u104 104),Z1388,Z1388⟩,⟨Z2310,Z7298,Z2310,Z2310⟩,Z3425⟩,⟨⟨Z681,(R (R Z5518 u32 32) u96 96),Z681,Z681⟩,⟨(R Z1680 u35 35),(R Z6584 u104 104),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2535 121),Z7637,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R Z969 u67 67),(R (R Z5636 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1838,(R Z6858 u104 104),Z1838,Z1838⟩,Z2857,Z3858⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4936 u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u121 Z1265 121),Z6036,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R Z7089 u74 74),Z2136,Z2136⟩,(R u126 Z3208 126)⟩,⟨⟨Z552,(R (R Z5350 u32 32) u96 96),Z552,Z552⟩,⟨Z1424,Z6352,Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z7337,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩,⟨⟨Z802,(R Z5585 u127 127),Z802,Z802⟩,⟨Z1724,(R Z6692 u108 108),Z1724,Z1724⟩,⟨Z2611,(R Z7718 u104 104),Z2611,Z2611⟩,Z3708⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,(R Z6888 u74 74),Z1902,Z1902⟩,(R (R Z2926 u116 116) u128 128),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5748 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6921,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5053 u117 117) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1339 u74 74),(R Z6128 u74 74),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2228,Z7209,Z2228,Z2228⟩,Z3326⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z5436 u32 32) u96 96),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1485,(R Z6444 u116 116),Z1485,Z1485⟩,⟨Z2429,Z7417,Z2429,Z2429⟩,Z3548⟩,⟨⟨Z859,(R (R Z5608 u32 32) u96 96),Z859,Z859⟩,⟨Z1760,Z6753,Z1760,Z1760⟩,⟨Z2680,Z7784,Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4795 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),(R Z5832 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z7005 u108 108),Z2038,Z2038⟩,(R u57 Z3033 57)⟩,⟨⟨Z452,(R (R (R Z5243 u32 32) u96 96) u117 117),Z452,Z452⟩,⟨Z1369,(R Z6216 u104 104),Z1369,Z1369⟩,⟨Z2253,Z7259,Z2253,Z2253⟩,Z3378⟩,⟨⟨(R Z646 u79 79),(R Z5499 u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u32 32),(R Z6520 u108 108),(R (R (R Z1577 u15 15) u23 23) u32 32),(R (R (R Z1577 u15 15) u23 23) u32 32)⟩,⟨Z2484,Z7556,Z2484,Z2484⟩,Z3589⟩,⟨⟨Z915,(R (R (R Z5624 u32 32) u96 96) u127 127),Z915,Z915⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6778,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2826,Z3822⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4833 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1215 84),Z5980,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),(R (R Z7048 u74 74) u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z535,(R Z5323 u117 117),Z535,Z535⟩,⟨Z1392,Z6292,Z1392,Z1392⟩,⟨Z2323,Z7314,Z2323,Z2323⟩,Z3441⟩,⟨⟨(R Z700 u74 74),Z5534,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u65 Z1695 65),Z6600,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z7652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨(R u84 Z1001 84),(R (R Z5640 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,(R Z6870 u108 108),Z1871,Z1871⟩,(R (R Z2875 u117 117) u127 127),Z3863⟩⟩,⟨⟨⟨Z291,Z4971,Z291,Z291⟩,⟨(R u121 Z1274 121),Z6052,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7131 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 Z3220 64)⟩,⟨⟨Z556,(R Z5402 u127 127),Z556,Z556⟩,⟨(R u84 Z1434 84),Z6368,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),Z7347,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5591 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1738,(R Z6712 u116 116),Z1738,Z1738⟩,⟨Z2622,Z7722,Z2622,Z2622⟩,Z3715⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5670,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z1923 u117 117),(R Z6892 u74 74),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z2940 57),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4408 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1070,Z5696,Z1070,Z1070⟩,⟨Z1937,(R Z6898 u74 74),Z1937,Z1937⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z297,(R (R Z4986 u32 32) u96 96),Z297,Z297⟩,⟨Z1288,Z6080,Z1288,Z1288⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z7161 u74 74) u116 116),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z561,(R Z5416 u127 127),Z561,Z561⟩,⟨Z1447,Z6392,Z1447,Z1447⟩,⟨Z2402,Z7364,Z2402,Z2402⟩,Z3517⟩,⟨⟨(R u1 Z825 1),(R (R Z5596 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1749,(R Z6726 u104 104),Z1749,Z1749⟩,⟨(R u99 Z2656 99),(R Z7755 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3727⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4616,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1108,Z5777,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6937,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z386 u104 104),Z5223,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1347,(R Z6160 u74 74),Z1347,Z1347⟩,⟨(R Z2238 u108 108),Z7227,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3341⟩,⟨⟨Z599,(R (R Z5441 u32 32) u96 96),Z599,Z599⟩,⟨Z1498,Z6470,Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7474 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3566⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1793 99),(R Z6760 u108 108),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2735,(R (R Z7810 u104 104) u116 116),Z2735,Z2735⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u8 8),(R Z7025 u116 116),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u121 Z3058 121)⟩,⟨⟨Z462,Z5271,Z462,Z462⟩,⟨Z1376,Z6244,Z1376,Z1376⟩,⟨Z2258,(R Z7278 u104 104),Z2258,Z2258⟩,Z3388⟩,⟨⟨Z653,(R (R Z5510 u32 32) u96 96),Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6546,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7599,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3596⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5629 u32 32) u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1831,Z6823,Z1831,Z1831⟩,Z2833,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1232 u96 96),Z6008,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2119 121),(R Z7057 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5343 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1404,Z6312,Z1404,Z1404⟩,⟨Z2336,Z7321,Z2336,Z2336⟩,Z3451⟩,⟨⟨Z758,Z5563,Z758,Z758⟩,⟨(R u65 Z1704 65),Z6664,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7674 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3679⟩,⟨⟨(R u84 Z1010 84),(R (R Z5645 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,(R (R Z6876 u104 104) u116 116),Z1885,Z1885⟩,Z2885,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4432 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u117 117),(R Z5707 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1971 u104 104),Z6905,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6100,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z7177,Z2189,Z2189⟩,Z3317⟩,⟨⟨Z565,(R Z5427 u117 117),Z565,Z565⟩,⟨(R (R Z1470 u30 30) u61 61),Z6412,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,(R Z7384 u108 108),Z2412,Z2412⟩,Z3524⟩,⟨⟨(R u65 Z845 65),(R (R Z5600 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R Z6738 u74 74),Z1753,Z1753⟩,⟨Z2667,(R Z7768 u116 116),Z2667,Z2667⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4648 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,Z5793,Z1121,Z1121⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6976,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5235 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z6184,Z1352,Z1352⟩,⟨Z2246,Z7237,Z2246,Z2246⟩,Z3355⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5463 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1536 126),Z6484,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,Z7506,Z2459,Z2459⟩,Z3572⟩,⟨⟨(R u84 Z894 84),(R (R Z5617 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1799 99),Z6767,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u126 Z2809 126),(R (R Z7835 u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4826 u32 32) u96 96),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R Z5869 u117 117),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R Z2056 u8 8),(R Z7039 u74 74),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u64 Z3077 64)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5291 u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1384,Z6260,Z1384,Z1384⟩,⟨Z2264,Z7282,Z2264,Z2264⟩,Z3415⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5514 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z6568,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z7620,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨(R u84 Z950 84),(R (R Z5633 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1835,(R Z6844 u108 108),Z1835,Z1835⟩,Z2842,Z3840⟩⟩,⟨⟨⟨Z247,(R Z4898 u117 117),Z247,Z247⟩,⟨(R u57 Z1248 57),Z6028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z7072 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z549,(R (R Z5347 u32 32) u96 96),Z549,Z549⟩,⟨(R (R Z1419 u20 20) u32 32),Z6340,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2346,Z7331,Z2346,Z2346⟩,Z3471⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u32 32),(R Z5580 u127 127),(R (R (R Z783 u8 8) u15 15) u32 32),(R (R (R Z783 u8 8) u15 15) u32 32)⟩,⟨Z1718,(R Z6680 u104 104),Z1718,Z1718⟩,⟨(R Z2607 u116 116),Z7699,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3694⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1897 u5 5),(R Z6885 u74 74),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2897,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4452 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨Z1975,Z6916,Z1975,Z1975⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z332 71),(R Z5041 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1336,(R Z6116 u74 74),Z1336,Z1336⟩,⟨(R Z2213 u35 35),Z7192,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3321⟩,⟨⟨Z580,(R (R Z5433 u32 32) u96 96),Z580,Z580⟩,⟨Z1475,(R Z6432 u104 104),Z1475,Z1475⟩,⟨(R Z2426 u15 15),(R Z7391 u104 104),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3545⟩,⟨⟨(R u65 Z853 65),(R (R Z5605 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6748,Z1757,Z1757⟩,⟨Z2672,(R Z7774 u116 116),Z2672,Z2672⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4782,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5819 u117 117),Z1128,Z1128⟩,⟨Z2032,(R Z6997 u108 108),Z2032,Z2032⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z5239 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z6200,Z1363,Z1363⟩,⟨Z2250,Z7248,Z2250,Z2250⟩,Z3373⟩,⟨⟨Z631,Z5485,Z631,Z631⟩,⟨Z1553,Z6500,Z1553,Z1553⟩,⟨(R u64 Z2464 64),(R Z7552 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3581⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6773,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 Z2818 126),(R (R (R Z7844 u104 104) u108 108) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4830 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),Z5968,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R u57 Z2091 57),(R Z7043 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3091⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5309 u117 117) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1389,(R Z6280 u108 108),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z7301,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3427⟩,⟨⟨Z692,(R (R Z5519 u32 32) u96 96),Z692,Z692⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6588 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2541 121),Z7646,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3627⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1842 u35 35),(R Z6859 u108 108),(R Z1842 u35 35),(R Z1842 u35 35)⟩,Z2858,Z3859⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4953 u32 32) u96 96),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u121 Z1268 121),Z6040,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z7101 u74 74),Z2140,Z2140⟩,(R u126 Z3209 126)⟩,⟨⟨Z553,(R (R (R Z5351 u32 32) u96 96) u127 127),Z553,Z553⟩,⟨(R u84 Z1428 84),Z6356,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2384 126),(R Z7338 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5588 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1726,(R Z6700 u108 108),Z1726,Z1726⟩,⟨(R Z2612 u116 116),(R Z7719 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3710⟩,⟨⟨Z1023,Z5656,Z1023,Z1023⟩,⟨Z1919,(R Z6889 u74 74),Z1919,Z1919⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4320 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4508,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5749 u117 117) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6923,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),Z5193,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1340 u74 74),(R Z6132 u74 74),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u99 Z2230 99),Z7216,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3327⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z5437 u32 32) u96 96),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1487,Z6448,Z1487,Z1487⟩,⟨Z2432,Z7428,Z2432,Z2432⟩,Z3550⟩,⟨⟨Z864,(R (R Z5609 u32 32) u96 96),Z864,Z864⟩,⟨Z1761,Z6754,Z1761,Z1761⟩,⟨(R Z2689 u20 20),(R Z7785 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R (R Z5834 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z7010,Z2041,Z2041⟩,(R u57 Z3034 57)⟩,⟨⟨Z453,(R (R Z5244 u32 32) u96 96),Z453,Z453⟩,⟨Z1370,Z6224,Z1370,Z1370⟩,⟨Z2254,(R Z7261 u108 108),Z2254,Z2254⟩,Z3382⟩,⟨⟨(R Z649 u79 79),Z5500,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u32 32),Z6524,(R (R (R Z1578 u15 15) u23 23) u32 32),(R (R (R Z1578 u15 15) u23 23) u32 32)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7572,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3591⟩,⟨⟨Z932,(R (R Z5625 u32 32) u96 96),Z932,Z932⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6783,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2827,Z3823⟩⟩,⟨⟨⟨Z185,(R (R (R Z4834 u32 32) u96 96) u117 117),Z185,Z185⟩,⟨(R u84 Z1220 84),Z5984,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),(R (R Z7049 u74 74) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5327 u32 32) u96 96),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1393,Z6296,Z1393,Z1393⟩,⟨Z2326,(R Z7315 u104 104),Z2326,Z2326⟩,Z3443⟩,⟨⟨(R Z701 u74 74),Z5545,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6608,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2556 u117 117),Z7654,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3663⟩,⟨⟨(R u84 Z1002 84),(R (R Z5641 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1873,Z6871,Z1873,Z1873⟩,(R Z2876 u127 127),Z3864⟩⟩,⟨⟨⟨Z293,(R (R Z4982 u32 32) u96 96),Z293,Z293⟩,⟨(R u121 Z1276 121),Z6056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7133 u74 74) u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 Z3221 64)⟩,⟨⟨Z557,(R Z5404 u117 117),Z557,Z557⟩,⟨(R u84 Z1435 84),Z6380,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z7348 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨Z811,(R (R Z5592 u32 32) u96 96),Z811,Z811⟩,⟨Z1740,(R Z6713 u74 74),Z1740,Z1740⟩,⟨(R Z2634 u35 35),Z7735,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3716⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5671 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1924,(R Z6893 u74 74),Z1924,Z1924⟩,(R u57 Z2941 57),(R (R Z4372 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4416,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5702 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6899 u74 74) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2950 121)⟩,⟨⟨Z298,(R (R (R Z4987 u32 32) u96 96) u117 117),Z298,Z298⟩,⟨Z1291,(R Z6084 u104 104),Z1291,Z1291⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7162 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z562,(R Z5417 u127 127),Z562,Z562⟩,⟨Z1461,Z6400,Z1461,Z1461⟩,⟨Z2403,(R Z7366 u108 108),Z2403,Z2403⟩,Z3519⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1750,Z6730,Z1750,Z1750⟩,⟨(R u99 Z2658 99),Z7756,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3729⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨Z1114,(R Z5784 u117 117),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6940,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z387,Z5224,Z387,Z387⟩,⟨Z1349,(R Z6168 u74 74),Z1349,Z1349⟩,⟨Z2243,Z7232,Z2243,Z2243⟩,Z3351⟩,⟨⟨Z606,(R (R (R Z5442 u32 32) u96 96) u127 127),Z606,Z606⟩,⟨Z1499,Z6472,Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7475 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3568⟩,⟨⟨(R Z888 u20 20),(R (R Z5614 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 Z1794 99),Z6763,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7813 u108 108) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R (R Z4813 u32 32) u96 96),Z141,Z141⟩,⟨(R u71 Z1174 71),(R Z5863 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u8 8),Z7026,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u121 Z3059 121)⟩,⟨⟨Z464,Z5274,Z464,Z464⟩,⟨Z1377,Z6248,Z1377,Z1377⟩,⟨Z2259,(R Z7279 u108 108),Z2259,Z2259⟩,Z3390⟩,⟨⟨Z654,(R (R Z5511 u32 32) u96 96),Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6548,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2507,Z7606,Z2507,Z2507⟩,Z3606⟩,⟨⟨(R u84 Z945 84),(R (R Z5630 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1832,Z6833,Z1832,Z1832⟩,Z2836,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z6012 u104 104),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z7059 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z546,(R (R Z5344 u32 32) u96 96),Z546,Z546⟩,⟨Z1410,Z6316,Z1410,Z1410⟩,⟨Z2342,Z7326,Z2342,Z2342⟩,Z3458⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),(R Z5565 u127 127),(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1712,(R Z6666 u116 116),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7676 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u84 Z1013 84),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,(R Z6877 u104 104),Z1888,Z1888⟩,(R u64 Z2887 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4436 u32 32) u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z5715,Z1076,Z1076⟩,⟨(R Z1972 u104 104),Z6906,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z322 71),(R Z5011 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6104 u74 74),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,Z7182,Z2196,Z2196⟩,Z3318⟩,⟨⟨Z566,(R Z5430 u127 127),Z566,Z566⟩,⟨(R (R Z1471 u30 30) u61 61),Z6416,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2413,Z7385,Z2413,Z2413⟩,Z3527⟩,⟨⟨(R u65 Z847 65),(R (R Z5601 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z6742 u74 74),Z1754,Z1754⟩,⟨Z2668,Z7770,Z2668,Z2668⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4716 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R Z5806 u127 127),Z1124,Z1124⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6978 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5236 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,Z6188,Z1355,Z1355⟩,⟨Z2247,Z7242,Z2247,Z2247⟩,Z3357⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z5476,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u126 Z1544 126),(R Z6488 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2461,Z7516,Z2461,Z2461⟩,Z3574⟩,⟨⟨(R u84 Z901 84),(R (R Z5618 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1803 99),Z6768,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u126 Z2812 126),(R Z7837 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3801⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4827 u32 32) u96 96),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),Z5956,(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨Z2083,(R Z7040 u74 74),Z2083,Z2083⟩,(R u64 Z3088 64)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5296,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1386,Z6270,Z1386,Z1386⟩,⟨Z2267,(R (R Z7283 u104 104) u108 108),Z2267,Z2267⟩,Z3422⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5516 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6578,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z7621 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1836,Z6850,Z1836,Z1836⟩,(R Z2848 u23 23),Z3841⟩⟩,⟨⟨⟨Z267,(R Z4899 u117 117),Z267,Z267⟩,⟨(R u57 Z1253 57),(R Z6030 u74 74),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R Z7073 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z550,(R (R (R Z5348 u32 32) u96 96) u117 117),Z550,Z550⟩,⟨(R u84 Z1422 84),(R Z6344 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),Z7332,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z797,(R Z5581 u117 117),Z797,Z797⟩,⟨Z1720,(R (R Z6684 u104 104) u116 116),Z1720,Z1720⟩,⟨(R Z2608 u116 116),(R Z7701 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3696⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5650 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1898,(R Z6886 u74 74),Z1898,Z1898⟩,Z2908,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4464 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5745,Z1088,Z1088⟩,⟨(R Z1976 u104 104),Z6919,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z5046 u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1337 u74 74),(R Z6120 u74 74),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2214 u35 35),Z7196,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3322⟩,⟨⟨Z589,(R (R Z5434 u32 32) u96 96),Z589,Z589⟩,⟨Z1479,(R Z6436 u108 108),Z1479,Z1479⟩,⟨(R Z2427 u15 15),(R Z7394 u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3546⟩,⟨⟨(R u65 Z854 65),(R (R Z5606 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z6750,Z1758,Z1758⟩,⟨Z2674,(R Z7782 u104 104),Z2674,Z2674⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4783 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),Z5829,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2033,Z7001,Z2033,Z2033⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5240 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z6210,Z1364,Z1364⟩,⟨Z2251,Z7251,Z2251,Z2251⟩,Z3375⟩,⟨⟨Z635,(R Z5487 u127 127),Z635,Z635⟩,⟨Z1566,Z6512,Z1566,Z1566⟩,⟨(R u64 Z2471 64),(R Z7553 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3583⟩,⟨⟨(R u84 Z905 84),(R (R Z5622 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6774 u104 104),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2821 u117 117),Z3808⟩⟩,⟨⟨⟨Z182,(R (R Z4831 u32 32) u96 96),Z182,Z182⟩,⟨(R u84 Z1209 84),Z5972,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),(R Z7045 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3095 u58 58)⟩,⟨⟨Z522,(R Z5312 u127 127),Z522,Z522⟩,⟨Z1390,Z6284,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7303 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3428⟩,⟨⟨Z693,(R (R (R Z5520 u32 32) u96 96) u127 127),Z693,Z693⟩,⟨(R u65 Z1692 65),Z6592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z7648 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u84 Z998 84),(R (R Z5638 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1848 99),(R Z6861 u116 116),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R Z2872 u117 117) u127 127),Z3861⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4965 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u121 Z1270 121),Z6044,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z7112 u74 74),Z2145,Z2145⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z554,(R Z5381 u127 127),Z554,Z554⟩,⟨(R u84 Z1429 84),Z6360,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2386 126),(R Z7339 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨(R Z806 u79 79),(R (R Z5589 u32 32) u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1729,(R Z6704 u116 116),Z1729,Z1729⟩,⟨Z2613,Z7720,Z2613,Z2613⟩,Z3712⟩,⟨⟨Z1032,Z5660,Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z6890 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5752 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6926,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5209 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z6136 u74 74),Z1341,Z1341⟩,⟨(R u99 Z2232 99),Z7221,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3328⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R (R Z5438 u32 32) u96 96),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1495,Z6452,Z1495,Z1495⟩,⟨Z2438,Z7438,Z2438,Z2438⟩,Z3551⟩,⟨⟨Z871,(R (R Z5610 u32 32) u96 96),Z871,Z871⟩,⟨Z1762,Z6755,Z1762,Z1762⟩,⟨(R Z2690 u20 20),Z7786,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4798 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),(R Z5836 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z7012 u108 108),Z2042,Z2042⟩,(R u121 Z3046 121)⟩,⟨⟨Z456,(R (R Z5245 u32 32) u96 96),Z456,Z456⟩,⟨Z1372,Z6232,Z1372,Z1372⟩,⟨Z2255,Z7266,Z2255,Z2255⟩,Z3384⟩,⟨⟨Z650,(R Z5503 u117 117),Z650,Z650⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z6528 u116 116),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7582,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3593⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5626 u32 32) u96 96),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1818,Z6787,Z1818,Z1818⟩,Z2828,Z3824⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4835 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1221 84),Z5988,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2112 121),(R (R Z7051 u74 74) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5340 u32 32) u96 96),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1394,Z6300,Z1394,Z1394⟩,⟨Z2330,(R Z7316 u108 108),Z2330,Z2330⟩,Z3445⟩,⟨⟨Z702,Z5551,Z702,Z702⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6628,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2560,(R Z7656 u108 108),Z2560,Z2560⟩,Z3674⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,(R Z6872 u116 116),Z1876,Z1876⟩,(R (R Z2877 u117 117) u127 127),Z3866⟩⟩,⟨⟨⟨Z294,(R (R Z4983 u32 32) u96 96),Z294,Z294⟩,⟨(R u121 Z1277 121),Z6060,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7139 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231⟩,⟨⟨Z558,(R Z5408 u117 117),Z558,Z558⟩,⟨Z1436,(R Z6384 u104 104),Z1436,Z1436⟩,⟨(R u126 Z2393 126),(R Z7349 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩,⟨⟨(R u1 Z814 1),(R (R Z5593 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z6714,Z1741,Z1741⟩,⟨(R Z2637 u35 35),(R Z7737 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3718⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5679 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1925,(R Z6895 u74 74),Z1925,Z1925⟩,(R u57 Z2945 57),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4420 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u117 117),Z5705,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6900 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R Z4988 u32 32) u96 96),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨Z1302,Z6092,Z1302,Z1302⟩,⟨(R Z2187 u74 74),(R (R Z7166 u74 74) u104 104),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z563,(R (R Z5418 u32 32) u96 96),Z563,Z563⟩,⟨Z1464,Z6404,Z1464,Z1464⟩,⟨Z2404,Z7371,Z2404,Z2404⟩,Z3521⟩,⟨⟨(R u65 Z840 65),(R (R Z5598 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R Z6731 u74 74),Z1751,Z1751⟩,⟨(R u99 Z2659 99),(R Z7757 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4636 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R (R Z5785 u117 117) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z6953,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1350,Z6172,Z1350,Z1350⟩,⟨Z2244,(R Z7233 u104 104),Z2244,Z2244⟩,Z3352⟩,⟨⟨Z609,Z5456,Z609,Z609⟩,⟨(R u126 Z1533 126),(R Z6476 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7477 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3569⟩,⟨⟨(R u84 Z891 84),(R (R Z5615 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1796 99),Z6765,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7833 u104 104) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3793⟩⟩,⟨⟨⟨Z156,Z4824,Z156,Z156⟩,⟨(R u71 Z1175 71),(R Z5867 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u8 8),(R (R Z7032 u108 108) u116 116),(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u121 Z3060 121)⟩,⟨⟨Z493,(R Z5276 u127 127),Z493,Z493⟩,⟨Z1379,Z6252,Z1379,Z1379⟩,⟨Z2260,Z7280,Z2260,Z2260⟩,Z3412⟩,⟨⟨Z657,(R (R Z5512 u32 32) u96 96),Z657,Z657⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z6552 u104 104),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7618 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1833,Z6839,Z1833,Z1833⟩,Z2837,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4875 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6016 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z7062 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3198 126)⟩,⟨⟨Z547,(R (R Z5345 u32 32) u96 96),Z547,Z547⟩,⟨(R (R Z1415 u20 20) u32 32),Z6328,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2344,(R Z7327 u104 104),Z2344,Z2344⟩,Z3469⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5571 u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1715,(R Z6668 u116 116),Z1715,Z1715⟩,⟨(R (R Z2585 u54 54) u58 58),Z7677,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u5 5),(R (R Z6879 u108 108) u116 116),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2888,(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4440 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z5716 u127 127),Z1077,Z1077⟩,⟨(R Z1973 u104 104),Z6911,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),Z5034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6108 u74 74),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2210 u35 35),(R Z7184 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3319⟩,⟨⟨Z577,(R (R Z5431 u32 32) u96 96),Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),Z6426,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,(R Z7386 u116 116),Z2415,Z2415⟩,Z3531⟩,⟨⟨(R u65 Z849 65),(R (R Z5603 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z6743 u74 74) u104 104),Z1755,Z1755⟩,⟨Z2669,(R Z7771 u104 104),Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4771 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R (R Z5813 u117 117) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z6986,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5237 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,⟨Z2248,(R Z7246 u116 116),Z2248,Z2248⟩,Z3359⟩,⟨⟨(R Z624 u5 5),Z5483,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u126 Z1545 126),Z6492,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2462 64),Z7533,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3575⟩,⟨⟨(R u84 Z902 84),(R (R Z5619 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1805 99),Z6770,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 Z2813 126),(R (R Z7838 u108 108) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3803⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z4828 u32 32) u96 96),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5960 u74 74),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),(R Z7041 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3089 64)⟩,⟨⟨(R Z517 u3 3),Z5305,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1387,Z6272,Z1387,Z1387⟩,⟨Z2295,(R Z7292 u116 116),Z2295,Z2295⟩,Z3424⟩,⟨⟨Z680,(R (R (R Z5517 u32 32) u96 96) u117 117),Z680,Z680⟩,⟨(R u1 Z1677 1),Z6580,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2521 57),Z7622,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩,⟨⟨Z961,(R (R Z5635 u32 32) u96 96),Z961,Z961⟩,⟨Z1837,(R Z6852 u108 108),Z1837,Z1837⟩,(R Z2850 u23 23),Z3854⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4900 u117 117) u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 Z1254 57),(R Z6032 u74 74),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2131,(R Z7076 u74 74),Z2131,Z2131⟩,(R u126 Z3207 126)⟩,⟨⟨Z551,(R (R Z5349 u32 32) u96 96),Z551,Z551⟩,⟨Z1423,Z6348,Z1423,Z1423⟩,⟨(R u126 Z2380 126),Z7335,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩,⟨⟨Z799,(R (R Z5583 u117 117) u127 127),Z799,Z799⟩,⟨Z1723,(R Z6688 u104 104),Z1723,Z1723⟩,⟨(R Z2610 u116 116),Z7706,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3707⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5651 u32 32) u96 96) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,(R Z6887 u74 74),Z1899,Z1899⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5746 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z6920,Z1977,Z1977⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z361 71),Z5049,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1338 u74 74),(R Z6124 u74 74),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u99 Z2226 99),Z7202,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3325⟩,⟨⟨(R Z593 u74 74),(R (R Z5435 u32 32) u96 96),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1484,Z6440,Z1484,Z1484⟩,⟨Z2428,Z7405,Z2428,Z2428⟩,Z3547⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z6752,Z1759,Z1759⟩,⟨Z2677,(R Z7783 u108 108),Z2677,Z2677⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4786 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),(R Z5831 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2036,Z7003,Z2036,Z2036⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z436 u74 74),(R (R Z5242 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1365,Z6212,Z1365,Z1365⟩,⟨Z2252,(R Z7253 u108 108),Z2252,Z2252⟩,Z3376⟩,⟨⟨Z644,(R Z5498 u127 127),Z644,Z644⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R Z6516 u104 104),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,⟨Z2472,(R Z7555 u116 116),Z2472,Z2472⟩,Z3585⟩,⟨⟨(R u84 Z906 84),(R (R Z5623 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6775 u108 108),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2825,Z3818⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4832 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1212,Z5976,Z1212,Z1212⟩,⟨(R u57 Z2097 57),(R Z7047 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z529,(R (R Z5314 u32 32) u96 96),Z529,Z529⟩,⟨Z1391,(R Z6288 u116 116),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z7307,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3430⟩,⟨⟨(R Z699 u74 74),Z5524,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u65 Z1694 65),(R Z6596 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z7650 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z6869 u104 104),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R Z2873 u117 117) u127 127),Z3862⟩⟩,⟨⟨⟨Z288,Z4968,Z288,Z288⟩,⟨(R u121 Z1271 121),Z6048,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z7122 u74 74),Z2151,Z2151⟩,(R u64 Z3219 64)⟩,⟨⟨Z555,(R Z5396 u127 127),Z555,Z555⟩,⟨Z1430,Z6364,Z1430,Z1430⟩,⟨(R u126 Z2388 126),Z7345,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5590 u32 32) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1735,Z6708,Z1735,Z1735⟩,⟨Z2620,(R Z7721 u116 116),Z2620,Z2620⟩,Z3713⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5661,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z1921 u117 117),(R Z6891 u74 74),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5760 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6928 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z366 71),(R Z5221 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1343,(R Z6148 u74 74),Z1343,Z1343⟩,⟨(R u99 Z2233 99),(R Z7222 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3337⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1496,Z6456,Z1496,Z1496⟩,⟨(R Z2449 u79 79),Z7447,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3563⟩,⟨⟨Z882,(R (R Z5611 u32 32) u96 96),Z882,Z882⟩,⟨Z1763,Z6758,Z1763,Z1763⟩,⟨(R Z2691 u20 20),(R (R Z7787 u104 104) u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4800 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5837 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z7022 u104 104),Z2044,Z2044⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,(R (R (R Z5246 u32 32) u96 96) u127 127),Z459,Z459⟩,⟨Z1373,Z6236,Z1373,Z1373⟩,⟨Z2256,(R Z7268 u108 108),Z2256,Z2256⟩,Z3385⟩,⟨⟨(R Z651 u79 79),(R (R Z5505 u117 117) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1590,Z6532,Z1590,Z1590⟩,⟨(R (R Z2504 u104 104) u128 128),Z7591,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3594⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5627 u32 32) u96 96),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1829,Z6800,Z1829,Z1829⟩,Z2830,Z3825⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4836 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1224,Z5992,Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z7052 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨(R Z543 u67 67),(R (R Z5341 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1397,Z6304,Z1397,Z1397⟩,⟨Z2332,Z7319,Z2332,Z2332⟩,Z3446⟩,⟨⟨(R Z703 u74 74),Z5559,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6656 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2563,Z7661,Z2563,Z2563⟩,Z3675⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,Z6873,Z1879,Z1879⟩,Z2878,Z3868⟩⟩,⟨⟨⟨Z295,(R (R Z4984 u32 32) u96 96),Z295,Z295⟩,⟨(R u121 Z1279 121),Z6064,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7158 u74 74) u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z559,(R Z5413 u117 117),Z559,Z559⟩,⟨(R u84 Z1440 84),(R Z6386 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2394 126),Z7356,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5594 u32 32) u96 96) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6715,Z1744,Z1744⟩,⟨(R u99 Z2651 99),(R Z7744 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3719⟩,⟨⟨Z1051,Z5690,Z1051,Z1051⟩,⟨Z1928,(R (R Z6896 u74 74) u104 104),Z1928,Z1928⟩,(R u57 Z2946 57),Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29125 ok29125)
