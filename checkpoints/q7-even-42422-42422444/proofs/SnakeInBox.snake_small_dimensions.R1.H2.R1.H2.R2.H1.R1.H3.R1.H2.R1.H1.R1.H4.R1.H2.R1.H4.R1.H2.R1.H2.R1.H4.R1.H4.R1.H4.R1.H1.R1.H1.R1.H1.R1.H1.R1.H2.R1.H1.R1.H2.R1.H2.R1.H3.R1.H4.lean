import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s20558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543429204) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 7453376393276635529224) (lf 123708011454609) (lf 123708011454609)) (lf 52232775721031) (lf 3309887)) (node (node (lf 1400971) (lf 119852807913526) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 7231817312605183361044) (lf 11879702695) (lf 11879702695)) (lf 123710025212121) (lf 3424633)) (node (node (lf 10403094675) (lf 119860458373206) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893667069982) (lf 972878685319921696) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 679987) (lf 136347495333899)) (node (node (lf 1286173) (lf 5534653800828964536328) (lf 1286173) (lf 1286173)) (node (lf 4899528773) (lf 7305793463174249873470) (lf 4899528773) (lf 4899528773)) (lf 17248821441) (lf 15436177510))) (node (node (node (lf 1335431) (lf 16644407416) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7305577262904345001996) (lf 1351717) (lf 1351717)) (lf 53332287332425) (lf 3342663)) (node (node (lf 7527046280383705464964) (lf 15033172022) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 7231871355800711905300) (lf 105564995944592) (lf 105564995944592)) (lf 15504007331) (lf 837755301926486044)) (node (node (lf 1237015) (lf 1035947767908483156) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 130857454305316) (lf 106115691323553) (lf 106115691323553)) (lf 8121147495) (lf 981886979388424203)) (node (node (lf 103914654638221) (lf 7305577260705321746440) (lf 103914654638221) (lf 103914654638221)) (lf 927853687049044106) (lf 3162383) (lf 1008892084880850972))) (node (node (node (lf 4630618117) (lf 1671220) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504774) (lf 7453178237092054122508) (lf 126455515504774) (lf 126455515504774)) (lf 122610245001371) (lf 3424599)) (node (node (lf 1302673) (lf 12885491776) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 891809493309505558) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 128108608643239) (lf 11543150603)) (node (node (lf 14564139159) (lf 9150593986731289870426) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 1044943976341749798) (lf 14161584323) (lf 14161584323)) (lf 136905775456441) (lf 1105992)) (node (node (lf 4228112407) (lf 792721504474497032) (lf 4228112407) (lf 4228112407)) (lf 5302214727) (lf 3195163) (lf 13691486236))) (node (node (node (lf 319495) (lf 16643981364) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 7453250294686092181516) (lf 95119232770189) (lf 95119232770189)) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 139277) (lf 126450682986568) (lf 139277) (lf 139277)) (node (lf 855787295844221082) (lf 828753601236353050) (lf 855787295844221082) (lf 855787295844221082)) (lf 9076870068535266164902) (lf 15302230027)) (node (node (lf 1269787) (lf 1103490769484300296) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 972886382975057990) (lf 125357547602052) (lf 125357547602052)) (lf 17249001695) (lf 126452897726550)) (node (node (lf 10625756950164884652048) (lf 891809492369981448) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1728595) (lf 3195179) (lf 1117018062383415324)))) (node (node (node (node (lf 155659) (lf 123156845822038) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1044953869933281288) (lf 2885984291) (lf 2885984291)) (lf 47834326425623) (lf 3440961)) (node (node (lf 1206973497100812292) (lf 136347495596086) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819226795) (lf 6051252713483388846100) (lf 12819226795) (lf 12819226795)) (lf 141302345490593) (lf 3539321)) (node (node (lf 12013723795) (lf 1117012568046501978) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 1044943975939096608) (lf 12953575583) (lf 12953575583)) (lf 2007251) (lf 5637586955)) (node (node (lf 18143888187405) (lf 792710509358055432) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528713) (lf 7969885260326791331908) (lf 4899528713) (lf 4899528713)) (lf 3350935) (lf 16644137080))) (node (node (node (lf 1597579) (lf 15301263412) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 1044916486805815308) (lf 94569074278532) (lf 94569074278532)) (lf 12691792317210438565960) (lf 3342667)) (node (node (lf 253969) (lf 16643981366) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 891813891221798932) (lf 3557187619) (lf 3557187619)) (lf 128108474179749) (lf 85770967351324)) (node (node (lf 10256777031044682629126) (lf 1117015860944044116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197695665) (lf 972874287676063782) (lf 141300197695665) (lf 141300197695665)) (lf 7986798647) (lf 1116994970222805003)) (node (node (lf 8117414157133615939732) (lf 1044916486537379848) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 112713566560397) (lf 3326223) (lf 837755297430192156))) (node (node (node (lf 10000343173) (lf 688180) (lf 10000343173) (lf 10000343173)) (node (lf 19864518664) (lf 6125039685380314759180) (lf 19864518664) (lf 19864518664)) (lf 999920078253801626) (lf 3227993)) (node (node (lf 1433739) (lf 12885590080) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 7305793441184017317910) (lf 34638576050203) (lf 34638576050203)) (lf 135805324288199) (lf 102266124582923)) (node (node (lf 12416360585) (lf 136354072559706) (lf 12416360585) (lf 12416360585)) (node (lf 15235342531) (lf 891809494651682858) (lf 15235342531) (lf 15235342531)) (lf 9445854497302812360920) (lf 1671307)) (node (node (lf 10805829783) (lf 7969714090555602108424) (lf 10805829783) (lf 10805829783)) (lf 14966972619) (lf 3391773) (lf 1116978477548601372))) (node (node (node (lf 1368199) (lf 125356808290358) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 127555697999884) (lf 103915728511117) (lf 103915728511117)) (lf 15101321435) (lf 3506535)) (node (node (lf 9731940489) (lf 15301525576) (lf 9731940489) (lf 9731940489)) (node (lf 12953559227) (lf 1071950180137648154) (lf 12953559227) (lf 12953559227)) (lf 136355080093924) (lf 9328574516)) (node (node (lf 85232590957989897410068490) (lf 1103490770423824406) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 47834058006599) (lf 891820490707484740) (lf 47834058006599) (lf 47834058006599)) (lf 16577847487) (lf 1008926172358901850)) (node (node (lf 123705863954589) (lf 855785093397463048) (lf 123705863954589) (lf 123705863954589)) (lf 6107586627) (lf 3473717) (lf 123156845822006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14631141466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 5903624713299868942348) (lf 12013838499) (lf 12013838499)) (lf 103367511432038939215151126) (lf 3178821)) (node (node (lf 112710479126669) (lf 136347495612470) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 7010483405318030360596) (lf 16040583343) (lf 16040583343)) (lf 1153045214564909216) (lf 3383707)) (node (node (lf 1220629) (lf 1117015866581385312) (lf 1220629) (lf 1220629)) (node (lf 21475369022) (lf 101166882258980) (lf 21475369022) (lf 21475369022)) (lf 2023603) (lf 123151745204235)) (node (node (lf 88521223397525) (lf 5534689829625983565832) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 1044957173836922968) (lf 48933166948361) (lf 48933166948361)) (lf 3227913) (lf 11544002588))) (node (node (node (lf 7158066364012550996100) (lf 105557948629044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 7305586270103599759372) (lf 125355869642884) (lf 125355869642884)) (lf 1794139) (lf 3260753)) (node (node (lf 647179) (lf 12482936890) (lf 647179) (lf 647179)) (node (lf 102266595197074) (lf 1044943975133790228) (lf 102266595197074) (lf 102266595197074)) (lf 1099004218327990436) (lf 981870486713761803)) (node (node (lf 10805764245) (lf 1008926169741606998) (lf 10805764245) (lf 10805764245)) (node (lf 9445602264933595480224) (lf 891813892429758502) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023655) (lf 13691314248)) (node (node (lf 1302559) (lf 828744803935240200) (lf 1302559) (lf 1302559)) (lf 112713499443340) (lf 3326229) (lf 8265006121918684200988))) (node (node (node (lf 11074117765) (lf 136347495612468) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 7231844329804901122060) (lf 102816082649251) (lf 102816082649251)) (lf 14832853197) (lf 3490139)) (node (node (lf 1695879) (lf 136352327729216) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 6125039693076896153626) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407143526567) (lf 11543412747)) (node (node (lf 14563942537) (lf 126458870415456) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 108864000622662) (lf 1613893) (lf 1613893)) (lf 2105589) (lf 119852807913483)) (node (node (lf 12819095707) (lf 792724803009429512) (lf 12819095707) (lf 12819095707)) (lf 16040845519) (lf 3178785) (lf 8265123215508996046876))) (node (node (node (lf 79174032212100) (lf 12885426230) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580123788) (lf 1044953870201716748) (lf 846773498580123788) (lf 846773498580123788)) (lf 14967070879) (lf 3359091)) (node (node (lf 11879456905) (lf 1117015860944044104) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 972878684917268506) (lf 12953559197) (lf 12953559197)) (lf 16644907236) (lf 9060286516)) (node (node (lf 120407060603027) (lf 16443572400) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687948871) (lf 130855038550084) (lf 56630687948871) (lf 56630687948871)) (lf 140753999085758) (lf 1117012562409111563)) (node (node (lf 12953329821) (lf 972878683709308936) (lf 12953329821) (lf 12953329821)) (lf 119860928987282) (lf 3408183) (lf 1008911881190768704)))) (node (node (node (node (lf 1335429) (lf 1117015864433901664) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 792714907673067532) (lf 15235080355) (lf 15235080355)) (lf 66526426882133) (lf 3162439)) (node (node (lf 112711552835717) (lf 14630469686) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 1044923084412551188) (lf 105564995961004) (lf 105564995961004)) (lf 15504023779) (lf 94568469200907)) (node (node (lf 10182981059645083369476) (lf 123151745466452) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691421873) (lf 891813892295540772) (lf 106115691421873) (lf 106115691421873)) (lf 1108019663920054450) (lf 102259413696523)) (node (node (lf 121506572230805) (lf 792714907404632072) (lf 121506572230805) (lf 121506572230805)) (lf 12175256455500754599946) (lf 3195149) (lf 837755296490635292))) (node (node (node (lf 2483101701) (lf 589876) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 828747003226963980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1558295504352788506) (lf 3424597)) (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (node (lf 169328347742228) (lf 792724803948953622) (lf 169328347742228) (lf 169328347742228)) (lf 1612353544697692198) (lf 10469212171)) (node (node (lf 12416458903) (lf 1117015860944044118) (lf 12416458903) (lf 12416458903)) (node (lf 5033730115) (lf 127555698212902) (lf 5033730115) (lf 5033730115)) (lf 206716307161176) (lf 123154362794056)) (node (node (lf 6375612447) (lf 1044917586049024008) (lf 6375612447) (lf 6375612447)) (lf 1695823) (lf 3277079) (lf 1008892084880998428))) (node (node (node (lf 13221798021) (lf 15033172020) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 7305649320498383061004) (lf 837765199679471754) (lf 837765199679471754)) (lf 14832738461) (lf 3342687)) (node (node (lf 7600842271574581133446) (lf 136353133035592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276699) (lf 7231844337501482516506) (lf 105015911276699) (lf 105015911276699)) (lf 9076870068535266394310) (lf 119858311290970)) (node (node (lf 972865490509791368) (lf 136354877866086) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 125907840311491) (lf 891817191635730494) (lf 125907840311491) (lf 125907840311491)) (lf 2007229) (lf 136347495596043)) (node (node (lf 14966841503) (lf 828755799051681800) (lf 14966841503) (lf 14966841503)) (lf 794703) (lf 3326241) (lf 8486511165991677591580))) (node (node (node (lf 352267) (lf 589878) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 6125012668180596998164) (lf 3154468903) (lf 3154468903)) (lf 53332690018337) (lf 3506547)) (node (node (lf 1543675923) (lf 13690912852) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 828753601639006240) (lf 35738356244535) (lf 35738356244535)) (lf 974931) (lf 5771788299)) (node (node (lf 6862900449933387776138) (lf 134705745281094) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1035941177349128326) (lf 127556906319946) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2105569) (lf 1117015860944044043)) (node (node (lf 123708011454621) (lf 7305766411889671651336) (lf 123708011454621) (lf 123708011454621)) (lf 12544182333624451366932) (lf 3506491) (lf 1409096))))) (node (node (node (node (node (lf 155653) (lf 123156845822036) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 7969885227341442498568) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 52232775720983) (lf 3350935)) (node (node (lf 1663115) (lf 123151745450038) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 7305604288900155785236) (lf 12819243183) (lf 12819243183)) (lf 123710025212065) (lf 3449251)) (node (node (lf 12013707411) (lf 123158993305686) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 127555698163744) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1666396739890462770) (lf 102263909990454)) (node (node (lf 18143888236565) (lf 5682227753418909384712) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 1044943977952362558) (lf 48933166964805) (lf 48933166964805)) (lf 3162371) (lf 1117019160485757030))) (node (node (node (lf 1597575) (lf 102258474139700) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 7453151215494289850380) (lf 3557072931) (lf 3557072931)) (lf 66526963769429) (lf 3162443)) (node (node (lf 7527046286980775231620) (lf 1117015860944044086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 7305658332095684329492) (lf 1466419) (lf 1466419)) (lf 128108474425541) (lf 864776894657298443)) (node (node (lf 47832446984211) (lf 1117012562409111636) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115557171377) (lf 828755801064947750) (lf 106115557171377) (lf 106115557171377)) (lf 8121147479) (lf 1008908580441292858)) (node (node (lf 121506572181645) (lf 7453151213295266594824) (lf 121506572181645) (lf 121506572181645)) (lf 981897982156300426) (lf 3211535) (lf 125354794991644))) (node (node (node (lf 2483200005) (lf 5772050484) (lf 2483200005) (lf 2483200005)) (node (lf 2617548809) (lf 7969687071156861091852) (lf 2617548809) (lf 2617548809)) (lf 120410684874907) (lf 3490135)) (node (node (lf 1433745) (lf 1008918479602712640) (lf 1433745) (lf 1433745)) (node (lf 16711688377) (lf 891813891356016662) (lf 16711688377) (lf 16711688377)) (lf 135805726957799) (lf 11543863348)) (node (node (lf 10805747849) (lf 15302606938) (lf 10805747849) (lf 10805747849)) (node (lf 15235326147) (lf 1044953871946547238) (lf 15235326147) (lf 15235326147)) (lf 136905775325369) (lf 1138760)) (node (node (lf 6375596055) (lf 828750301493461000) (lf 6375596055) (lf 6375596055)) (lf 6375989323) (lf 3244315) (lf 85767679016988))) (node (node (node (lf 581639) (lf 102259413696566) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 891809492638416908) (lf 103915460059277) (lf 103915460059277)) (lf 12913153249393756454942) (lf 3539297)) (node (node (lf 2214731785) (lf 688200) (lf 2214731785) (lf 2214731785)) (node (lf 855787295844155546) (lf 792727003240677402) (lf 855787295844155546) (lf 855787295844155546)) (lf 9076870067985174806694) (lf 1409163)) (node (node (lf 50031738724379) (lf 134705744773128) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878448541828) (lf 127556637818950) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17249001663) (lf 1138774)) (node (node (lf 10625756967207516225552) (lf 909823890879496200) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5839167571) (lf 3375413) (lf 126454307012636)))) (node (node (node (node (lf 548875) (lf 1409110) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 130857454075912) (lf 2886000675) (lf 2886000675)) (lf 52232641372183) (lf 3506497)) (node (node (lf 1206980094170578948) (lf 123151745466422) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452267) (lf 6125039689778361270292) (lf 16040452267) (lf 16040452267)) (lf 1153045214564942040) (lf 3187075)) (node (node (lf 14161207443) (lf 125359359623264) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 1044953871543894048) (lf 12819325103) (lf 12819325103)) (lf 2007219) (lf 5771804683)) (node (node (lf 1279039888305635348) (lf 828739306377019400) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964745) (lf 1044943978355015748) (lf 48933166964745) (lf 48933166964745)) (lf 3449251) (lf 112161730035740))) (node (node (node (lf 1335443) (lf 442420) (lf 1335443) (lf 1335443)) (node (lf 125355869642914) (lf 1071938084570038284) (lf 125355869642914) (lf 125355869642914)) (lf 12691900407449987481672) (lf 3178833)) (node (node (lf 647185) (lf 112162668970042) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 127555698065428) (lf 3959873587) (lf 3959873587)) (lf 1099005867797004484) (lf 85767544340491)) (node (node (lf 10256777044239291965446) (lf 1867860) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197695649) (lf 127555161341990) (lf 141300197695649) (lf 141300197695649)) (lf 7986667575) (lf 105562176553024)) (node (node (lf 8117414157133615939724) (lf 1071938084301602824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 121509793849485) (lf 3178773) (lf 918836589034422300))) (node (node (node (lf 11074084997) (lf 123151745466420) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 6272613637970259607564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 990912328639266970) (lf 3359067)) (node (node (lf 1695883) (lf 12885606464) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629418) (lf 7969885235038023893014) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 135805324288167) (lf 102266125246522)) (node (node (lf 14563844233) (lf 1035953273654001760) (lf 14563844233) (lf 14563844233)) (node (lf 14161633475) (lf 127555698245674) (lf 14161633475) (lf 14161633475)) (lf 9445854497302812360888) (lf 136353133035531)) (node (node (lf 12819112095) (lf 1044923083607244808) (lf 12819112095) (lf 12819112095)) (lf 16040714443) (lf 3440925) (lf 1008892084881113116))) (node (node (node (lf 1630343) (lf 12482723894) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 7305793435686459179020) (lf 103915460010125) (lf 103915460010125)) (lf 15101321423) (lf 3539303)) (node (node (lf 10805715085) (lf 704584) (lf 10805715085) (lf 10805715085)) (node (lf 12685107373) (lf 891809493577941018) (lf 12685107373) (lf 12685107373)) (lf 15638249700) (lf 102258474123275)) (node (node (lf 102815008792731) (lf 1103490770692259866) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630151028807) (lf 909834889216999492) (lf 56630151028807) (lf 56630151028807)) (lf 16577716415) (lf 1008926169741606923)) (node (node (lf 12953329823) (lf 882806691161735176) (lf 12953329823) (lf 12953329823)) (lf 6107586579) (lf 3506485) (lf 1409078)))) (node (node (node (node (lf 1106053) (lf 1117012565899018330) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 6051198665889813790732) (lf 15235063971) (lf 15235063971)) (lf 1777753) (lf 3195205)) (node (node (lf 112711552868493) (lf 1008926169741606966) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 7231844334202947633172) (lf 106114751783085) (lf 106114751783085)) (lf 1153045214430691488) (lf 9060286475)) (node (node (lf 46732801187861) (lf 1867980) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028256) (lf 891809494249029668) (lf 175926223028256) (lf 175926223028256)) (lf 1859795) (lf 126453166161974)) (node (node (lf 88521223397517) (lf 5682263782215928414216) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973286921) (lf 130857454731352) (lf 5973286921) (lf 5973286921)) (lf 3260681) (lf 1116987276057837596))) (node (node (node (lf 1089541) (lf 13690798132) (lf 1089541) (lf 1089541)) (node (lf 3691307043) (lf 6051225687487578062860) (lf 3691307043) (lf 3691307043)) (lf 52232909840411) (lf 3342673)) (node (node (lf 385031) (lf 1116994970223018042) (lf 385031) (lf 385031)) (node (lf 169328347856932) (lf 1044953870738587668) (lf 169328347856932) (lf 169328347856932)) (lf 1099005867796758692) (lf 1008892087498440732)) (node (node (lf 10134659209) (lf 14630469718) (lf 10134659209) (lf 10134659209)) (node (lf 9445602263833815416992) (lf 909828290939273254) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2039929) (lf 9060384840)) (node (node (lf 2214846491) (lf 7231799291609604079624) (lf 2214846491) (lf 2214846491)) (lf 120960038027404) (lf 3162391) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 1035947767908483124) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 7305631306099873546252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14832853149) (lf 3539291)) (node (node (lf 1433759) (lf 13690896456) (lf 1433759) (lf 1433759)) (node (lf 105016045559979) (lf 6272613645666841002010) (lf 105016045559979) (lf 105016045559979)) (lf 135805726941383) (lf 11543863380)) (node (node (lf 14564139169) (lf 9150621011627589025888) (lf 14564139169) (lf 14564139169)) (node (lf 11953868501719538221060) (lf 118759605272664) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2105565) (lf 123154362794068)) (node (node (lf 14966579355) (lf 828753600028393480) (lf 14966579355) (lf 14966579355)) (lf 1071978770998051014) (lf 3211553) (lf 8486484144393913319452))) (node (node (node (lf 1138699) (lf 13690798134) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 5682272796012252938260) (lf 846771849111306380) (lf 846771849111306380)) (lf 1008928926708908190) (lf 3391859)) (node (node (lf 11879587985) (lf 1867848) (lf 11879587985) (lf 11879587985)) (node (lf 12684992669) (lf 127555698114586) (lf 12684992669) (lf 12684992669)) (lf 16040911055) (lf 4832264203)) (node (node (lf 120409073885339) (lf 16443572408) (lf 120409073885339) (lf 120409073885339)) (node (lf 98530627489893313900199942) (lf 909835988728627270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753998954686) (lf 125359359058016)) (node (node (lf 15100813469) (lf 999900281473581064) (lf 15100813469) (lf 15100813469)) (lf 48933972254741) (lf 3359035) (lf 12886310976)))) (node (node (node (node (lf 1597573) (lf 1867948) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 828743704692031500) (lf 12013887651) (lf 12013887651)) (lf 53332287348809) (lf 3211591)) (node (node (lf 112711552966797) (lf 1117012562409111606) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 7305649324896429572116) (lf 97318457409680) (lf 97318457409680)) (lf 15369789635) (lf 94568470110236)) (node (node (lf 10537312403) (lf 15301525588) (lf 10537312403) (lf 10537312403)) (node (lf 106115691421857) (lf 127555698196516) (lf 106115691421857) (lf 106115691421857)) (lf 2040053) (lf 102260219002891)) (node (node (lf 103914386186381) (lf 828743704423596040) (lf 103914386186381) (lf 103914386186381)) (lf 120410416455883) (lf 3244301) (lf 85766739247132))) (node (node (node (lf 4630585349) (lf 136347495497780) (lf 4630585349) (lf 4630585349)) (node (lf 95668720124038) (lf 7010456379322219577356) (lf 95668720124038) (lf 95668720124038)) (lf 122610379350171) (lf 3490133)) (node (node (lf 81605370723245044590002182) (lf 1117018064396681274) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 828753600967917590) (lf 30239992635415) (lf 30239992635415)) (lf 1612353544697462822) (lf 10470121500)) (node (node (lf 14563942551) (lf 136354743648342) (lf 14563942551) (lf 14563942551)) (node (lf 5033746499) (lf 130854233096230) (lf 5033746499) (lf 5033746499)) (lf 25233924184) (lf 123151745351691)) (node (node (lf 2080595991) (lf 5903651732698609958920) (lf 2080595991) (lf 2080595991)) (lf 647243) (lf 3293463) (lf 10469572636))) (node (node (node (lf 1105927) (lf 1117015860944044084) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 828753600296828940) (lf 97318390292645) (lf 97318390292645)) (lf 1008927827197264028) (lf 3408225)) (node (node (lf 1187857) (lf 5772050504) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 7305631313796454940698) (lf 105015911211163) (lf 105015911211163)) (lf 9076870068535266394278) (lf 123156846141536)) (node (node (lf 972878684649324680) (lf 1103463281693196296) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840311429) (lf 891820490170613828) (lf 125907840311429) (lf 125907840311429)) (lf 1810621) (lf 123154362794070)) (node (node (lf 1318945) (lf 7305676339897124077576) (lf 1318945) (lf 1318945)) (lf 794697) (lf 3227943) (lf 123155772080156))) (node (node (node (lf 614411) (lf 123158993305654) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 6272586620770541846548) (lf 4228243499) (lf 4228243499)) (lf 6510338081) (lf 3252619)) (node (node (lf 1812111379) (lf 119860458373204) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211759) (lf 7305658338692754096160) (lf 35738356211759) (lf 35738356211759)) (lf 974899) (lf 119852807651339)) (node (node (lf 8043492070650799079562) (lf 134705745313866) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126457193447558) (lf 127557845844056) (lf 126457193447558) (lf 126457193447558)) (lf 2105537) (lf 1867787)) (node (node (lf 12953329809) (lf 7305793433487435923464) (lf 12953329809) (lf 12953329809)) (lf 1531270608053633044) (lf 3522875) (lf 136350985551944))))) (node (node (node (node (node (lf 548869) (lf 1409108) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8191246156226359771144) (lf 1335331) (lf 1335331)) (lf 65426915254343) (lf 3375425)) (node (node (lf 1155085) (lf 15301509174) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 7969687075554907602964) (lf 16040468655) (lf 16040468655)) (lf 141302345490649) (lf 3473785)) (node (node (lf 14161191059) (lf 1008926176989413466) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 7305793446681575456800) (lf 12953575611) (lf 12953575611)) (lf 2023669) (lf 105557411676171)) (node (node (lf 18143888236557) (lf 5903588682303826657288) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 1044953873557159998) (lf 40136939708425) (lf 40136939708425)) (lf 3195139) (lf 16644104312))) (node (node (node (lf 1204363) (lf 4832280628) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 7969660049559096819724) (lf 125905692565667) (lf 125905692565667)) (lf 66526426865737) (lf 3195211)) (node (node (lf 139275) (lf 1867830) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 7969741118750436147220) (lf 3691421747) (lf 3691421747)) (lf 128108474425509) (lf 85770967253020)) (node (node (lf 47832447049751) (lf 125359358738516) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115557171361) (lf 101166882275366) (lf 106115557171361) (lf 106115557171361)) (lf 8121147447) (lf 125356808290315)) (node (node (lf 6936696433977169445004) (lf 7969660047360073564168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 981897982089117834) (lf 3244303) (lf 10469425180))) (node (node (node (lf 4630683653) (lf 123151745450036) (lf 4630683653) (lf 4630683653)) (node (lf 19864535076) (lf 1044919785340747788) (lf 19864535076) (lf 19864535076)) (lf 999920078253867210) (lf 3178841)) (node (node (lf 1695889) (lf 125358017347648) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 972878684648833046) (lf 16644571321) (lf 16644571321)) (lf 131407277777095) (lf 11543166987)) (node (node (lf 12416458901) (lf 1117018066544164954) (lf 12416458901) (lf 12416458901)) (node (lf 13624729795) (lf 1044957170481479718) (lf 13624729795) (lf 13624729795)) (lf 141303956185305) (lf 119860458373131)) (node (node (lf 6375858207) (lf 7231844327605877866504) (lf 6375858207) (lf 6375858207)) (lf 6375989319) (lf 3326235) (lf 1008892084881096732))) (node (node (node (lf 1122439) (lf 102260219002934) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 891813890684928012) (lf 103915728511141) (lf 103915728511141)) (lf 12913153249393488019486) (lf 3424615)) (node (node (lf 139273) (lf 136347495596104) (lf 139273) (lf 139273)) (node (lf 846779546229620890) (lf 7453250302382673575962) (lf 846779546229620890) (lf 846779546229620890)) (lf 136904835916005) (lf 136350985551883)) (node (node (lf 85231410240267290920763402) (lf 1103463281961631756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125358017388676) (lf 127557845778520) (lf 125358017388676) (lf 125358017388676)) (lf 17248805055) (lf 136348502523990)) (node (node (lf 10805829789) (lf 972874285662797832) (lf 10805829789) (lf 10805829789)) (lf 6107603027) (lf 3391797) (lf 136349911810076)))) (node (node (node (node (lf 286739) (lf 1008926174841929818) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 5534689831825006821388) (lf 11208532131) (lf 11208532131)) (lf 65426780905495) (lf 3522881)) (node (node (lf 95117487743109) (lf 15301525558) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 6272613642368306118676) (lf 12819226791) (lf 12819226791)) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 12013756563) (lf 1035951073288568928) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299262110) (lf 1044957170078826528) (lf 864796144299262110) (lf 864796144299262110)) (lf 2023651) (lf 119852807667723)) (node (node (lf 1279039888305635340) (lf 7231754255613330292744) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973286981) (lf 1044953873959813188) (lf 5973286981) (lf 5973286981)) (lf 3178761) (lf 94568469676060))) (node (node (node (lf 1597587) (lf 136347495350324) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 5682272791614206427148) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16711950553) (lf 3211601)) (node (node (lf 253963) (lf 125358017298490) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 7305793440084505690132) (lf 12550824099) (lf 12550824099)) (lf 1099005867797004452) (lf 85770967367708)) (node (node (lf 84023517546408279781031942) (lf 136354743648340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9445602264933595545776) (lf 855785095410728998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2040055) (lf 105562176651328)) (node (node (lf 8117414155484147122316) (lf 5903633718300100444168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 121509793800333) (lf 3195157) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 15301525556) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 828750301761896460) (lf 102816082665643) (lf 102816082665643)) (lf 999919527894007962) (lf 3391835)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (node (lf 1414164371814629402) (lf 1044943975268007958) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 128108608413863) (lf 105564659515403)) (node (node (lf 14564139157) (lf 15302656096) (lf 14564139157) (lf 14564139157)) (node (lf 15235375299) (lf 1044953872214982698) (lf 15235375299) (lf 15235375299)) (lf 9445854497302812229816) (lf 9060401236)) (node (node (lf 14966595743) (lf 828752500516749320) (lf 14966595743) (lf 14966595743)) (lf 14966972615) (lf 3490077) (lf 10469687324))) (node (node (node (lf 1122313) (lf 1116994970222805046) (lf 1122313) (lf 1122313)) (node (lf 846773498580123812) (lf 7969885229540465754124) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101321375) (lf 3285391)) (node (node (lf 11879456909) (lf 136347495612488) (lf 11879456909) (lf 11879456909)) (node (lf 12685107357) (lf 882806692369694746) (lf 12685107357) (lf 12685107357)) (lf 136355080093924) (lf 102263909990452)) (node (node (lf 120407194837147) (lf 134702523793446) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687899719) (lf 999906881764573252) (lf 56630687899719) (lf 56630687899719)) (lf 16040845503) (lf 125358956036107)) (node (node (lf 15100813471) (lf 891813890416492552) (lf 15100813471) (lf 15100813471)) (lf 14698569923) (lf 3522869) (lf 12483657786)))) (node (node (node (node (lf 1138821) (lf 125359359361120) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 6124985642184786214924) (lf 11476983971) (lf 11476983971)) (lf 53332287348821) (lf 3227973)) (node (node (lf 95118293049477) (lf 125358956036150) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 7305631310497920057364) (lf 106114751766673) (lf 106114751766673)) (lf 1859683) (lf 13691314187)) (node (node (lf 10182836931262867980292) (lf 136354744336504) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 21475368992) (lf 972874287541846052) (lf 21475368992) (lf 21475368992)) (lf 1859763) (lf 1105974)) (node (node (lf 103914654638235) (lf 5903624711100845686792) (lf 103914654638235) (lf 103914654638235)) (lf 1663051) (lf 3326217) (lf 112160655441948))) (node (node (node (lf 872488965) (lf 5637734452) (lf 872488965) (lf 872488965)) (node (lf 3691372583) (lf 6125012663782550487052) (lf 3691372583) (lf 3691372583)) (lf 1558297154224275530) (lf 3375445)) (node (node (lf 385055) (lf 12482953274) (lf 385055) (lf 385055)) (node (lf 169328347856916) (lf 5903651740395191353366) (lf 169328347856916) (lf 169328347856916)) (lf 1892455) (lf 1008892084880637963)) (node (node (lf 14563860629) (lf 1117012562409111638) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 972878685722574886) (lf 1597507) (lf 1597507)) (lf 206716307161176) (lf 5637734411)) (node (node (lf 2214846487) (lf 7305586267904576503816) (lf 2214846487) (lf 2214846487)) (lf 990904631520952460) (lf 3211543) (lf 112160655605788))) (node (node (node (lf 11074183301) (lf 14630469684) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 7969714092754625363980) (lf 783720904639398026) (lf 783720904639398026)) (lf 15101305037) (lf 3162463)) (node (node (lf 1695903) (lf 123158993305672) (lf 1695903) (lf 1695903)) (node (lf 105016045559963) (lf 828750302701420570) (lf 105016045559963) (lf 105016045559963)) (lf 135805726941351) (lf 11543863382)) (node (node (lf 14564139145) (lf 136354475212896) (lf 14564139145) (lf 14564139145)) (node (lf 1459205866317692932) (lf 122058140155998) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2105533) (lf 126452897726548)) (node (node (lf 12819095703) (lf 7305658325498614562824) (lf 12819095703) (lf 12819095703)) (lf 6510207049) (lf 3244321) (lf 9150566931048665137180))) (node (node (node (lf 106507) (lf 5637734454) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 5903633724897170210836) (lf 846773498580074636) (lf 846773498580074636)) (lf 1843297) (lf 3424627)) (node (node (lf 792721505079361672) (lf 15435874376) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 864795044787617948) (lf 7305793443383040573466) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040911023) (lf 13690634251)) (node (node (lf 102815008776339) (lf 1103490773510832196) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217785703672605851654) (lf 972886383511928902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753462083774) (lf 1035951068658057312)) (node (node (lf 106113677893777) (lf 127555697967112) (lf 106113677893777) (lf 106113677893777)) (lf 1531272257522516036) (lf 3391803) (lf 11543412808)))) (node (node (node (node (lf 1138823) (lf 136354744074360) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 7010429357724455305228) (lf 15235113123) (lf 15235113123)) (lf 66526963769431) (lf 3227975)) (node (node (lf 6346382602072256233604) (lf 125359358738486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 792724803814735892) (lf 864788446912544912) (lf 864788446912544912)) (lf 15369789603) (lf 85765531074571)) (node (node (lf 10537312389) (lf 704596) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 7305766427282834440228) (lf 106115691389105) (lf 106115691389105)) (lf 2007269) (lf 102260353220619)) (node (node (lf 121506572230797) (lf 7010429355525432049672) (lf 121506572230797) (lf 121506572230797)) (lf 120410282221763) (lf 3260685) (lf 112160655458332))) (node (node (node (lf 1409392645) (lf 13690896436) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 7231817308207136849932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 121510733373595) (lf 3539285)) (node (node (lf 1187979) (lf 136351925076026) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1044926383081701398) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777123) (lf 1116978478555529244)) (node (node (lf 12416376969) (lf 15435874390) (lf 12416376969) (lf 12416376969)) (node (lf 13356277955) (lf 7305793449980110340134) (lf 13356277955) (lf 13356277955)) (lf 141303956300009) (lf 15301926984)) (node (node (lf 4228112411) (lf 828747002958528520) (lf 4228112411) (lf 4228112411)) (lf 647239) (lf 3326231) (lf 112160655720476))) (node (node (node (lf 73735) (lf 1867828) (lf 73735) (lf 73735)) (node (lf 103915728511147) (lf 7305658327697637818380) (lf 103915728511147) (lf 103915728511147)) (lf 1826911) (lf 3440993)) (node (node (lf 1140957193) (lf 123151745450056) (lf 1140957193) (lf 1140957193)) (node (lf 102816351084699) (lf 7969714100451206758426) (lf 102816351084699) (lf 102816351084699)) (lf 8781695141208057757862) (lf 123156845821963)) (node (node (lf 972878685320429704) (lf 1103464381204840456) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125358017388738) (lf 972885283463430212) (lf 125358017388738) (lf 125358017388738)) (lf 140753864720572) (lf 123151745466379)) (node (node (lf 53330676293661) (lf 101166882029576) (lf 53330676293661) (lf 53330676293661)) (lf 598033) (lf 3457321) (lf 9150593952646429409308))) (node (node (node (lf 1155211) (lf 1671222) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 828747003763834900) (lf 4228243495) (lf 4228243495)) (lf 6510288929) (lf 3375481)) (node (node (lf 1812127763) (lf 123158993305684) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211743) (lf 1044926383752790048) (lf 35738356211743) (lf 35738356211743)) (lf 811091) (lf 15301246987)) (node (node (lf 8043618172539944263818) (lf 134705745428568) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 126457663250566) (lf 127558248497246) (lf 126457663250566) (lf 126457663250566)) (lf 17249018081) (lf 136354743648267)) (node (node (lf 15100813457) (lf 7969876220142187741192) (lf 15100813457) (lf 15100813457)) (lf 1531272257522401300) (lf 3244351) (lf 123158993928288))))) (node (node (node (node (node (lf 155655) (lf 136350985551956) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 1044943974328483848) (lf 2617548835) (lf 2617548835)) (lf 48934106488855) (lf 3408193)) (node (node (lf 9887580933094851559428) (lf 688182) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 1044919785877618708) (lf 11745452199) (lf 11745452199)) (lf 123710025179297) (lf 3506553)) (node (node (lf 10403111059) (lf 14631403610) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 7969885240535582031904) (lf 12953575599) (lf 12953575599)) (lf 2007267) (lf 9060286518)) (node (node (lf 15944730714125) (lf 6124949611188743929864) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286983) (lf 7453376426261984362564) (lf 5973286983) (lf 5973286983)) (lf 3227907) (lf 16643981323))) (node (node (node (lf 1335435) (lf 119852807667764) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8191020978444014092300) (lf 125905692565637) (lf 125905692565637)) (lf 66526963769417) (lf 3244363)) (node (node (lf 139271) (lf 136354743648310) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 1044926382947483668) (lf 3959857203) (lf 3959857203)) (lf 125909316706469) (lf 112160655245323)) (node (node (lf 10256632915856606773254) (lf 15033172052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288670369) (lf 891809494383247398) (lf 106115288670369) (lf 106115288670369)) (lf 7986798679) (lf 12483387450)) (node (node (lf 8117288054694580748428) (lf 8191020976244990836744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 121509793849541) (lf 3260687) (lf 1116978477548355612))) (node (node (node (lf 9463472261) (lf 15301509172) (lf 9463472261) (lf 9463472261)) (node (lf 19864535048) (lf 6051252709085342334988) (lf 19864535048) (lf 19864535048)) (lf 999920078253867162) (lf 3211609)) (node (node (lf 1302667) (lf 13691781184) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 127555698081814) (lf 1531963) (lf 1531963)) (lf 131407277777063) (lf 11543863350)) (node (node (lf 14563942549) (lf 9150621008329054142554) (lf 14563942549) (lf 14563942549)) (node (lf 14161600707) (lf 130857454321702) (lf 14161600707) (lf 14161600707)) (lf 136904835801273) (lf 1671179)) (node (node (lf 10805829787) (lf 7305631303900850290696) (lf 10805829787) (lf 10805829787)) (lf 13893198023) (lf 3375389) (lf 10469670940))) (node (node (node (lf 1237127) (lf 1008908577555300406) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 972878683977744396) (lf 97318390243469) (lf 97318390243469)) (lf 123710025195727) (lf 3457383)) (node (node (lf 270353) (lf 123151745466440) (lf 270353) (lf 270353)) (node (lf 855786745484361882) (lf 8191120065332397817882) (lf 855786745484361882) (lf 855786745484361882)) (lf 136355080093924) (lf 3624304651)) (node (node (lf 85232590831888008332066826) (lf 1103490769752735756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 47833655337027) (lf 127556101013566) (lf 47833655337027) (lf 47833655337027)) (lf 16577847519) (lf 136347495612427)) (node (node (lf 106113677910173) (lf 127555161096200) (lf 106113677910173) (lf 106113677910173)) (lf 6107619411) (lf 3424565) (lf 1409076)))) (node (node (node (node (lf 548883) (lf 1035947772606201946) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 5682263784414951669772) (lf 11476967587) (lf 11476967587)) (lf 103367511432038939215151174) (lf 3547567)) (node (node (lf 95118293082253) (lf 704566) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 828750302298767380) (lf 16040452263) (lf 16040452263)) (lf 1153045214564941984) (lf 3416479)) (node (node (lf 14161240211) (lf 15034056800) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 828753601907441700) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 123154362794038)) (node (node (lf 1279038238836817932) (lf 7305541231908302716936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4899512329) (lf 1044953874094030918) (lf 4899512329) (lf 4899512329)) (lf 3211529) (lf 1035922482765021212))) (node (node (node (lf 1597603) (lf 12482723892) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 5903633720499123699724) (lf 125355399856260) (lf 125355399856260)) (lf 16644833497) (lf 3244369)) (node (node (lf 385035) (lf 13691732026) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 7969885233938512265236) (lf 12550824083) (lf 12550824083)) (lf 9003056068993060733092) (lf 85767678558219)) (node (node (lf 86871553228934) (lf 16643981396) (lf 86871553228934) (lf 86871553228934)) (node (lf 9445602264933595545760) (lf 882806693175001126) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712130791) (lf 105558753935371)) (node (node (lf 8117414157133615890572) (lf 792716006916276232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 120960038027460) (lf 3227925) (lf 864776895194464284))) (node (node (node (lf 10000375941) (lf 704564) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 7010483400919983849484) (lf 102815948431523) (lf 102815948431523)) (lf 15101305051) (lf 3440987)) (node (node (lf 1433735) (lf 1117018064799334464) (lf 1433735) (lf 1433735)) (node (lf 1414164371814563866) (lf 6051252716781923729434) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 131407143526599) (lf 11543830612)) (node (node (lf 12416458889) (lf 1117018066946818144) (lf 12416458889) (lf 12416458889)) (node (lf 8338874188302428700867) (lf 104465954111550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9187586568371679461560) (lf 5772050443)) (node (node (lf 10671579287) (lf 7305649318299359805448) (lf 10671579287) (lf 10671579287)) (lf 16040714439) (lf 3522845) (lf 1116978477548617756))) (node (node (node (lf 9740205138888510980100) (lf 105557948629046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1071967771384430604) (lf 792728653582860428) (lf 792728653582860428)) (lf 14967070927) (lf 3482023)) (node (node (lf 10805715081) (lf 14630469704) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 891813891624452122) (lf 12953559213) (lf 12953559213)) (lf 16644907238) (lf 105557411659787)) (node (node (lf 102814874558611) (lf 1103490771497566246) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687883331) (lf 127556503666756) (lf 56630687883331) (lf 56630687883331)) (lf 140753999085790) (lf 14630469643)) (node (node (lf 10805813393) (lf 909828288926007304) (lf 10805813393) (lf 10805813393)) (lf 14698569875) (lf 3359031) (lf 112163072344128)))) (node (node (node (node (lf 1204357) (lf 15033794656) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 6272559594774731063308) (lf 12013854883) (lf 12013854883)) (lf 48934106603593) (lf 3342661)) (node (node (lf 112710479093893) (lf 1035947767908483126) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 7969714097152671875092) (lf 864788446912544912) (lf 864788446912544912)) (lf 6913024035) (lf 9060401163)) (node (node (lf 10182981046450943836164) (lf 16644669560) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691421881) (lf 127555161325604) (lf 106115691421881) (lf 106115691421881)) (lf 1728691) (lf 1138742)) (node (node (lf 86322065875085) (lf 6124985639985762959368) (lf 86322065875085) (lf 86322065875085)) (lf 1486230763019452426) (lf 3178765) (lf 10469408796))) (node (node (node (lf 1409359877) (lf 123151745351732) (lf 1409359877) (lf 1409359877)) (node (lf 6912663591) (lf 6272586616372495335436) (lf 6912663591) (lf 6912663591)) (lf 1558297154224275482) (lf 3391829)) (node (node (lf 647199) (lf 1116994970223034426) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 792723704437309462) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1612353544697692230) (lf 125354794778635)) (node (node (lf 10805764233) (lf 125359358738518) (lf 10805764233) (lf 10805764233)) (node (lf 4765294659) (lf 999900283486847014) (lf 4765294659) (lf 4765294659)) (lf 25233924214) (lf 9060401224)) (node (node (lf 4228128799) (lf 7969669054559328321544) (lf 4228128799) (lf 4228128799)) (lf 120960037978252) (lf 3227927) (lf 85767544700956))) (node (node (node (lf 13221666949) (lf 1117012562409111604) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 1044923083875680268) (lf 837765199746654346) (lf 837765199746654346)) (lf 15101304989) (lf 3318163)) (node (node (lf 1695919) (lf 1671240) (lf 1695919) (lf 1695919)) (node (lf 105015911276715) (lf 7010483408616565243930) (lf 105015911276715) (lf 105015911276715)) (lf 131407143297191) (lf 119858310889483)) (node (node (lf 828750302433935496) (lf 16644866168) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1459212463588810756) (lf 15570763952) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 2007261) (lf 688139)) (node (node (lf 14966579351) (lf 1044926382142177288) (lf 14966579351) (lf 14966579351)) (lf 647241) (lf 3277089) (lf 1026943870812553244))) (node (node (node (lf 221195) (lf 123151745351734) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 6051225691885624573972) (lf 1433647) (lf 1433647)) (lf 6510338137) (lf 3473779)) (node (node (lf 1204243) (lf 16643981384) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7305649331493499338784) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 5637570571)) (node (node (lf 120409073868947) (lf 134705745264708) (lf 120409073868947) (lf 120409073868947)) (node (lf 113263053914246) (lf 127556637884486) (lf 113263053914246) (lf 113263053914246)) (lf 2105593) (lf 1117015861950873696)) (node (node (lf 123705863938193) (lf 130854232850440) (lf 123705863938193) (lf 123705863938193)) (lf 1531272257522515988) (lf 3440955) (lf 11543429192)))) (node (node (node (node (lf 1204359) (lf 15436447846) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 7231790286609372577804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 66526426882121) (lf 3260743)) (node (node (lf 7526974222789667537028) (lf 1035951066443415606) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 828753600833699860) (lf 105564995960976) (lf 105564995960976)) (lf 15504007363) (lf 837755296490422283)) (node (node (lf 85771907383428) (lf 136347495612500) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389089) (lf 7969885242734605287460) (lf 106115691389089) (lf 106115691389089)) (lf 2023543) (lf 102263910219834)) (node (node (lf 88521223348365) (lf 7231790284410349322248) (lf 88521223348365) (lf 88521223348365)) (lf 8043708269824413548682) (lf 3326221) (lf 981870486713974812))) (node (node (node (lf 2483134469) (lf 15302492212) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 7305604284502109274124) (lf 126455045701766) (lf 126455045701766)) (lf 122610245066907) (lf 3359063)) (node (node (lf 1187975) (lf 1008911876090298432) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 101166882144278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 128108608643271) (lf 1116978477548142603)) (node (node (lf 14563860617) (lf 16643981398) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 7969885243834116915238) (lf 13624713411) (lf 13624713411)) (lf 136905775456473) (lf 126452897726536)) (node (node (lf 6375596059) (lf 7305604282303086018568) (lf 6375596059) (lf 6375596059)) (lf 778319) (lf 3162395) (lf 1035940074951065628))) (node (node (node (lf 188423) (lf 15435874356) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1044926382410612748) (lf 97318390292621) (lf 97318390292621)) (lf 53332690034775) (lf 3490145)) (node (node (lf 2214731789) (lf 15301509192) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844221098) (lf 1044923084815204378) (lf 855787295844221098) (lf 855787295844221098)) (lf 9076843046387410583718) (lf 123156846174304)) (node (node (lf 972878685320413320) (lf 134702523547656) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 112163408068740) (lf 909835988191756358) (lf 112163408068740) (lf 112163408068740)) (lf 17249001711) (lf 123154631229526)) (node (node (lf 10625612834976808796176) (lf 882802293115224072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1513262256589701136) (lf 3522857) (lf 15302098972))) (node (node (node (lf 1269899) (lf 5772050486) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 7010456383720266088468) (lf 11879702699) (lf 11879702699)) (lf 1585320401457315872) (lf 3408249)) (node (node (lf 10134659219) (lf 1671252) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148527) (lf 891813892027105312) (lf 34638576148527) (lf 34638576148527)) (lf 811059) (lf 126453166161972)) (node (node (lf 8043618172539877081226) (lf 5460866824533992112136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177349128326) (lf 15973810360) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17249018049) (lf 15435874315)) (node (node (lf 15101075617) (lf 1044942874816839688) (lf 15101075617) (lf 15101075617)) (lf 48934106587207) (lf 3277119) (lf 1671340))))))
set_option maxRecDepth 524288 in
private def p20558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x782345c0fd0366165c2ce85bf0bae05940ef82c7061e0c32341c4a906870cf41b0434186860d0428c467b8aee2ec233cc01b17690fae06f8c2687d30fa41f5458987821622125c079049519de0728c68825b09f4096411581f60452038c06b00e119d60da8c5a8cdf0ef462f466d80ea318a333c393179119960338bc280df0174037416580ee0592044c0750111022e03a808a82cf01dc0b3416980ee05a21bac06306e90e5e03d839686e7018c1b9423980c208e2094c05f025104ae02f812a824f017c093408780ea021a1ccc07b0731198634186748c931a0c33246418d0619022e4c68f0b91004633d80108c4719ec32445af8cf616ba2d0c68b0b41160e34585828c1f1a2c311460d8c1e18322fdc60f0bf517b630785ec8bbf183c2ef45cf8c1e173a32fc6610cbd194633086508c871984321463b8cc218ea2e6c6610b99196633786668b0f1a442c346038c061962319c6030c65185e30186168baf19b42eb45858d1a1612309c68d0c25140e33c85028ce319dc28145878ce2140a008c587002116162c280108b07160c0084c1781fa017c60b41a78366069a61bc069186d2f960408be484a702041294bdd8a362f721cfc083073d028e03e80a2814301f405044ad8a3a12b21d0c083074108fe034823e847b01a411e42598102096212ac08104a9152628d8548825f019c097409f80fa027a04ec07d013912ae28e84aa8967147425944af8a3a12ba258c51d0961152e28d854a8a9f146c2a7454d8a3615325d0c07f174105ee03f817a82f301fc0bc437b80d60dea1bec06b06f92f061a28bc09903012c5d64c7f8af215720d3c07701f6060c0b241a5834e156c0d24c7d808e03a45d5437f80d60dfa32bc2eb05c5180632b86008c53180c3144c7b8b2e16fe34585be847701a4015823a980b01a46024c79841a0a3c60c4363805e0d8a5d1c0811745169e1e684e28177169c05d4c77805600840974c75850a0a7a639c6190b19162602e807b0b123172638c61b0c4b1a343124c6f810209fc06c43a381060e8a636c05d18d9307605d8c1d025131b6037800506e50e9604183a498d701a414080d898d30e3c1ef412d837a01dc0964c67818a319606b829a825b03f415e812c848301a41204c63806a0222630c0c5053d31761dd805d0676317262fc05d18bb0e241ba45a98b5202ea62dc05d0251316606080d30535315e17c81de98ab164431745a18b4202ea339c68f0ce6140a629c33d06bd3146187829e8bff19b42ff4c0f8176303c0f14c13802202ec6098584982b020460a46158cf61852310c6030c41313e18e829e8b47168c05d4115806e0174071818300de16b408a4c4d8b22166a125c2c90495312e1f3845f086d30ce0348c32988b034c6224c4980f2092a2fac68f0be9311e02e80e3036a077c09385b70ba93116060829e987303b461c4c4381e60a7a620c6330c06167a61fc113119130a603e80ed04ce30a261ec1ff092530ee34086089873099c14d4c37850208ea2eec66f0bb930d6089888698670a046024c3197be11fa458c7ad022622c2326c68f0c991a0634186808c6f1a3c31b4c2f854e0ad2616c2a7056516b62d6868d0b1d30960748c248bb719ec2ed4c2b8baa164633d8590825b017c05d8c1d025917ce34885f28b331a342cc4c2980a202722f0c68d0bc1309e0d981850176021c2d0868b0b2d309603e80470139162631080bb0b1216a22d2c5a50175187633d861c984703f460d4c2180962eaa60fcc1d0175306e60d80ba8b6f19ec2db4c1d8b6e19ec2d24c1b8b4e16e409345b38d1616ca604c0bb1812163260cc0690475305e0dd81268b831a342e04c15841e096230cc68b0c31304e34685a2982317440f04c0f981217420bec07f02f930362d9868b0b19302e2e98bbf8d1a16b2118c0810461095e0418bbe84630a2412b422b84560064118417f80fe041c0bf4c098d161682603c069051a3016106823a980701ac19e837a9803006c017822897ff03c414d4bfd80fe05fa10cc217043214625f1c2f108b22f8a5fdc67f0bcb1a3c2f2458b8d02162c304831097f30f8c1fb4bf78a4e0db4207465d88fe0f8c32e863907ed181630285ef8d2217ba5fac2a5046e0afa33ac6750a052fce2e586398d0618e2325c64b0d22171a5f8c52d0ae12fbe348864a97db140c32786830ce92fae31a863f8d2218fa5f4c2e105c60ab412a4be78b96179e34185e697cb0874145825497c707d404881aa97c30bc42ae42538512094a1f5c3e507d60d4c00886110d16160a5efc6810d0619725eec5770a952f6e20b8bd987c60fd25ebc017005a0d7a5eac2e105ca0204107828904a92f4e18282e097a3020c1e3834507492f3e06080c508e52f362bd8bcb85de15725e4c387140d0dde0358376978f187c2dcc66d0b712f1625f84c90a312f0e0eb812e8427032c0688030842308441098518978301ac1e38376977f0f241d24bbd87a203625ddc10507e12ee622a83b2976f07342394bb5805a047a32ac68b0ca92ece05f80cd04052ec628d852d0a992ebe0698202975b01940788070975701940384ba981e60c9c14f437980d60cf41bc4ba788b20bcc2ae4ba588b215725d1c28b04ad2e86087817a973f144c28784df09b20a3c11d4b9d8a4a14e2165c2ab05f20b2a5cdc45f17330f9c21a4b97846e09125cac3db1221) (ReplayFast.packedGroup 6 0x355614f89e48e1f1c3c11b87748d4b1a9408986f09aa70c3c6a44d0985e634226a8c45302e606a26a7c0f91839353622c835e9a93033c05f829e9a8f0c146a1c2e90661333e229855c98f734fc6174c6d80d22c92588c24316212f8e38382370e7d2f2e035806906da2d0256bc06b00d22a3e24c84de94fb01ac03289ed04862c6253dc013004208ba539c5930c3e0e24636421f8a26145c10f4a4b85d60b823a4c0e1037e061c219808718f61d2251dc453035d28be19b838306e528b61e7837e8f130ea43c0c33f073d1d2607d818702cd1d0e10c8c188e4f0274050872385da2e920b4c43302d10d361a685188e3f09e411c4713821604ba381c05509610636325818c8dff0ba42ae46e98a6215ba36cc581179513e627c84fb1a8d0e160e58d1a81970bcc04d82708147014c05140c98e2e1e0400e86e30dd203240138c1905de032c05e807d0052020411b86ff0e0609cc36c84a918420dfc3a189d3165e0e1459846ff803a1ba437f87038a5a1ba237fc4eb0db11ba639386e305de01f4040827304421e2438985370cfe1a142f285dd185a1ba45cb86fe8dbf14bc36cc57f0a951b56296854a8da715fc28d855c8d97009c60c46c7810601f41d946c3885a153235dc45907651a6e239857485932a3c53e818514350ade2278a7a803b333c1618789056e007436382c905561494369869b0d76106436a46bb8d86044c15a85ed0d1214e2164c6c70a4a0bc46a486df0da6108c29c867f0c6e07c403e807f03560694229811114ea1b6200ec7170d9603240138c19064e0c7403e807f003a069416486ba803b350c06580c9018e007403f8be30e910b265258a3b059228b2365c2ef0d4301f40408270856f1b2c38f8ccf05861e2438182b70d420bbc29280c900fa0204013807f183214dc34285dd0e460884138831d064e091451d8a2d057a29cc0c18187145d1c8e1778ab48e3f0b0c3c487030d960adc6a146ed854a0ad215bcd4915ae1c8c1108d4d02221bb415282b70bda1a2438f4d4d85de01f4040807f034a0c9c1384d4985e201f403f8d488e3f2e7420e871e9a972a240c28a12945b01f403f8a2d14751c4e29285210e252a3633f85e5185929ee041807f08d21122525c08114f6292c0c281871519292e53d807d0102285c0c18a4a9a93115c0fc81aa94eb0f941fb4a7394e628340c28a749a8f0fdc6a2c2b51a7f17b431e4ad785e22ad603e808104e528b656b82bd14e62ad40c48a2c999f031c012812e897b12f428c4ad780fa01fc5688a79031228d2548c2ef00fa00540408027179a333c1394a7b80fa020403f8a3715a6062453d4a4f819202f414f4a3b80fa01fc51d8d3f1522061c5274a3b94762b5a53fc5ed14fd350e0128015023d313601a806f189a19b26a0c0c9017a0a6a53fc6890a6d28ee53f8189147534fe0c18185143929560c38a549a7b086c10e85188aa315542a882ad0a3208741724d3b81fa307269cc07b0786168269bc27d038a169269ac47708c934ce0e882db02f134c60798d2f83960362696c0f31a57073406c4d29879e0df2693c1cb05060c841864d2587ca10da665cccb06e5348e01a80869a43135c11e4d1f837603f40b24d1d8c1a194a613c045184d346e040828901b116b61c883f30b5a01ba68cc0f901fa283a2d6c5ad022d345e0868bfc983b017c60e4d15895208ba689c5790add344614a82ef012609c2687c1cf020e04ba1b2c3c706c9307e0da8c1f025534360e882db05120c32150c0ed01410a6615080c30531342e2f386089a13116404d81ae9a0f0f8c20a83f69a0b0b0c2a64365868a0dfa1aec35d00360d92681c0531a030ea419f835e99ff18dc1fa4cfd82e606b22fbc5f70bce30ba67dc41919ea0fda67cc45302e6111a67bc49d006133d631d8cf38d0e14e2678c67f0a7133be24e849b006133b621183f506a20eda675c2eb0ab933a629c8c3b062507de0fb81e901b1339e089818e99cb17cc2e342d1854e0b42671c5730ae20b7c1458ce187a213da2b5c56b05c1337e03b807503ba063266ec3cb09ed336e1f2843899b301f407580d899af005c1144be388b22f8c17880d900fa06aa338c4b90cb219c2647cc8f03bd3356029809e99a701541174cd18312021a667c51d045d333601d838506ea332e639806e999333245b0839116b533261c2838b16b9331e227845502f6005c04f4cc5808e027a5d0c1cf020e05e2248c43f1741123624885530919330e0788cc1809a2eaa65fc1c1057a049a65ec17902fa043c22244d3886211ca267c02d020604141bf84cf09a6146265dc28305390d261a483470a3132e61a0835e86330c6414e4cb7850603cc1908296996b08bc659c02f06c132c61df85a0995f019c0ea80d8995b12a42784cab86461572654c035071e329e0378ca5989a021a651c605062132861428296993f0a1414d4c9d83b20c325dec1d91779326e23e83de99330cdc1b94c9781fe04ba64ac05906bd324e016837699230784647c0870b32174a5dec291177932361e6837c991731541ef4c89867a321e1e68376990b030c060830c99071794303831098d313141bf4c638952151c2784c5f84d6157262dc33d06ed30462d08c10984f0fcc08b4bc98302047a5dacbb506192f0e0108228976b0a442b74bb181ae0c32348c62b07bd1a3e02880eb04d6068404e468d88fa)) (q (ReplayFast.packedGroup 6 0x19c20889b08ee716f4232c60308c91d4e032806b0ea627b23b4c31907f2097403580230026154c1af845508a20e9c378877307122aa45b98aef0866051c3b4847b15fd1dce032802300260d7c2a9831908a21bc41d38455133627bc4de8433028e1da423d89c28d2b148c29c43f984ba1174035802113921a545298145136e0fe44ce895b07260e3c3b98b88936f11745298145136d294e0a2848c93b314dc5fd82b48d2b01ac34a838907262aba34ac06b00ca1a544d04323864635224e4c06b13b20e2454d4975871e25d24dbc389070e019c03289c9136e11ec208c40b0eb50fe6035806700ca271c501847d136a100c3ad425d94f60e2420883f904ba29ec53e839300d62dd41c78a5317112afe1218b1294fb0e240358a7d15370e4c5ba4a7d8afa16041624a7b84ba0fe4208806b00ca276453d8a03071a27ec52985811a92278253dc9d900ca033c1c3838113fa28fc53d849313cb2ea44f24a7b80ca16046a489e494a728fc0a28492947f008c009845506bd2766035806513da0e1c4f849a7937e265e175817892bf14b42a4465b836a078a18cc023002614741b0425d932e1044032825d029a27ca12ec41107f2265c4d383db019e02fc0348065090e1204242814d13a6257c4e1855d0cb609e413e89d913d2277412e83188cb70e0403289eb024a039c03389b1036a0ef406780bf00b616842e881e3061e196a4ddc0cf017e0a6a4d3c997082201ac032814d13d9265e208806b029a35743a9c06b00d20e244d343f98e56265c1ed81230eee01943a9842513760fe41c089fc87f30f6c09187770ea6109403289bb00ce26dc4cb83510a7619fc31b83f908121d6a4ddc389132f0f6c091877700d601944cb8753084a1cac4d5ca03071e2e224cbc3db0822048c3bb806b00ca00843a984251356265c4ce49ab80d601a40a689a796622ddc39f8a7c934b19fc2f286ec932f280c4ad87738ee6090c4cb499d80d601a46af8b3e932f0e4c58f495b87262e3a208c41100d601944d08ab1133e1e0e0348aa30e7e090c54d47618046004c1af4411871210423aac06500d2265c06780bf04fa26746278998882301944cd8411132a054c34ac3871349104603289a700ce076c0ac872b135601944ad806703b605642408485133e10442ae802300260d8425180e707020ef421684131322266c00f876106da1d5434a846907e11d860328069132e019c4c8805b0d2e1ccc2b6899c8eab1e0c3aa87610812103467a83f88d2b01944ad84c30d2a14624c9c61f0c3a16e42d280090251261624c84ac930713c42778775893212c21f5c07707d51dce2548cd289c3179415c44dd89c2143426e473f895229ea39ec4a904ce08b211ac075006a021c2cd85970b6e168411a81268e731ce456d818714a51ce60c48183147d1cde13482968e670af413e8c1e8e63026c1db472b824610ba387c33b07311c1e0dd8d3a8de3033400f817b0e462ff234ac01f00420ac417482c48d2719fc2f282b28cbb140c4ca897f030a264a281c503130a061c4dd45038312060c4c1412580ca01d403d869513160ea44f741239aaa197409185470a06049232dc29f13b918d62a38503819e02fc0358065053e27741c48b50857735744f641259aaa197409187070e6e14ac39983e308261ce42a381250a7e033c05f806b00d2019c14f8b25157e2d546ad82bb057a140c2758b4f092a15b427145ef80ca27d2208c0651351048e091852d07b61d6c1b78ad70ee50dbe3ba870f1795048e09182238a5a2f72092c06700ca18ec32f8d0708fe04440ed8156824719746aa85430e561ce439987070e6e1bc415283e30246049415985e30de20a9415985e90bba14ac0358069172e1cfc26f84950b0d049611084b30e79048e39983e30a560a94349841300b6008c009835106c20fd456b86350c7a18dc39f85ef0c7e17b432d8237081e104415982b508fe0afc1de836f024a048c021822301ce0bec60946d585da354232ec2c30afe197436a46a5807601bc1aa86130b1d197632e86a50e62146c06880cf019a02fc0348d5b166e11cc6368451179a0a6a32ec6a509ca19740888d5717c60f6c3a94be39aaa104c1ed8be29aaf0e3c6b24beb87c62fda5f1c75b0eea0f8c5fb8beb07f11a963b983db0e7919763528023002619744cf836109ca0f6c035875b0eea0db4554465d8d4a3554209806700ca1ce439981570e6e076c32e46a59aae0194033815703e201ac011801317c613941b08d5d0d492f8e6ab8d6700d6008c0098d5b06c235745f14d6780ca019c0ab81f100d601a459883890d4b1a943994d5780ce01946ab873302ae07c43524d5780d2019401180131aca274c6ab89ea9acb01ac032838113d9267e035899f07120e3c556499f80d601944d08381133d35761c4838f16d1355e6ad83609aab357433d852d058615dc2a480cf017e01946ab8d651aa9355e06780bf00d2356c6ab4d65819e02fc0348013004208bc6ab80cf017e090c14f8b149abb35746b0c2c30cf535766ae80cf017e01ac0328d61070e0e4c14f89e09ac31cf403580651ab6199c38382370e7e14bc56b4d5b89ca356c1ed870e9abb35746b04ccd866e33326b1c06b00d22c9a6b0c7331abf01ac0348065070e0e4c4ea4d5d9aba1ce420b875a9abb105421087369ab713945f14d59848627926abc29f1651) (ReplayFast.packedGroup 6 0x2c2439f838f160902fe05f8123071e0c0c0358b5b0e7e2d8a05fc3d502460e4c1c7819504ba044406780bf00d6008c00980cd063a0a5c684835f058a2e2431a8b8a819b097409180cd071e0654131826901f2354c11a426380d601a4011801312de098c59e426980d6019c011801312d22b24131cd4d08c908d60358c47057a090c5c08b830e7e2c720cac0cd04ba0444033806502b2104c091838f064a10b435486ad0d7a0f8c291853519fe19fa066c25d03120604091806b017e019c009838f019a25a45618a311592027c1d684651581033600f8181019a0974091838f046a05ec0c4819500d602fc034801304c626744b78b3114ba2cf45a08265013a119418b826906050c5e035806904ca25bc2a38465195a09b2131c25d019a060400f8123071e08d40bd818900d6098c5328a6b12ce09942328a6284cb008c009845106bd098e066801f02f6048c032825d022202fc0338013013e098c0ab845104ca0c64232426580d625d4232426384c602fc009809f071e01ac1d48b5a84c70994066801f02f20b1c035831707ae098a18bc07b16bd0996035801f04fa09e45ac8d331691098e0da80f901c601ac02d85a318361784181823304d231245a442358306060403580bf002625ac39c8aef15ea027c1d6846515d50656091825d00d602fc00985550ab2156c132848f046a06540c08183071e098c39c809d04d62bbc2328302832b048c132855b0aaa124c247845d062e0bc417980cf017e0652131c06b0046004c3a9832b0882098c53542358ab61554132848f08ba124c091825d02220334011801f002602140c4831705da06945fe844117720e3c1af818901c601ac034806700b62cf45648b8701f206d41dd8234862f104c21686a90d5a1af41f18523081e190c679426587aa099412e811100d60c5c0d28739064b0f6c35943178ab615642aa812306de0c0c194831684cb048c035832b064a298c034806b14ba156c2ac80cf017e0ca414b824304ca29621eac25d0222019c0328156864b09740c4832b064a048c01b83db036a038c6484195852e0654181432584ba01ac0338a3107b60c92195c0cd017e007c009819b132e0272192c1890d660bcc36d4317819e02fc39b430380d62afc6b1419580262f0a091c06500d6019c4da825d13da048c0ca89c7036a03e409485b70baa039c1ed81e1030206244c7806500d602fc009809d0606276c12f89e08607039c032806b00ce26d40da80f9025216dc2ea85b50bc201a44ea80cd003e01e413c820b183a31241ea82c703c205e40c189be834306240d04269817e004c130809c8343037c043419580d601940ca815314050656032806b019a02fc01180130e9a10841f9842513f60d7c0d08269032a115410182c30eed09a60328067082604440ac419580ca01ac4b081950aba0cac5d9857d0ec90656032806b00ce26d407c806913aa033400f8749025216ec3008269137e05e40ca82c713f209f415e830284d301940358067136a03e409485b50b32004c05f824b131e027413489e0849700f40c3808a83431d34035806507e627ec011801306be1164035806512c211944f0412384ba01940358067136a03e403489d513da258408880cd017e008c00f801302460c5c5018403082e0e3450289fb147e122424985c1064a27e465f85b5177e068412589bf0ea605e422082eb0e4e098e5dc835e849701940358067136a03e403489d5197e16d45df81a10bc209f405f8013133e263c347809d04c6273c4ed82070495267e01e8187022d0686032806b00ce26d407c81810342045c01e898e864b0c94032806b019e03340ca89bf061a01940358067136a03e44b080bf00260b1c1758727131e00f40c38d1f022e16bc2e14195819a007c0ca474980ca01ac03389b5019a007c0e081bb13f226fc0cac19505aa05e22e0ca3f00d601942e0448980ce01942448158862f0194035812313da097406880cd017e008c00f801302a6267c18b8481089e115422b8a0502f60d7c1cf809f137e27ec500898f008a1d224cfc57902450c5e12e806500d627b40918475138e039c18b85c192c2157218bc06500d6019c4da81b501f201a44ea80cf019a267c0f085d50ba616dc2e08cbf13f20c5c18682c705aa069c4df499f80d601940c4898f019a02fc0358065003e004c0c08183134e02722a1c18919210dbe009802118be08a2091c06500d627b403389b50246280c0a989c70046004c4cf847b1342151c2a1899106c22b5c1b749a180ca01ac03389b5024610bc501499f80d6019403389b502461cac50141238806106c20f81230eed266e0358065138a0e044e3499180d601944c6ca07070227fa230c38113190fe61c089de84bb118412e806b00ca0fe44f68783870227aa3b4c06700ca0e044d943f984ba0fe40a6899e88c30e3c2304755893212aa230c25d071201ac1fc8b69029a2ab2208c4610c0616f212ec02300260d7c20883f9029a0972232cd4906530ca4655425d84ba1da41e2841107f2019c03283891322102c232847b02a62652232c0650eaa0f74232475580ea01ec4bf83a913451196032875500ce26440e1805b08ca16a23b4c76900d62ac403580650f0626823b4c411029a0fe23a9c0cd003e2ff4176817a882309743a9876900ca0fe422e83891336051c4e1847b082215e4247441180ca))) (q (q (ReplayFast.packedGroup 6 0x1ddc12a493d87ce20022c5c58b0a6d148629085231279276e0ce82728eef12743bb49d5854a19cc67849d181d602724e7c5050a0e13624e6c30508c90ff66a283fc9393006461b4969882e0f8c4b449c7846e12ea4e0c23706da2c9a4c8c4b3095a0d6c67b4925932224923dcc42508461ee21c2c2ed08a20e6c0b9834d088e144c28b8bd505c212c414483a904aa06ac4e0802107091d6e3ad8d06938b106421288e68d271a4c5ce49c1812207bc0d549bf9a160ae24ddc1db062912be296856e85670a94159434d88a60bb4257434b86960d3249bc419084624da4dbc42309f3044c27c48f980a2027a3e1c41d0f851bc620e88f889f313e4378484b8832212a4d9c42f1669268e08984f9134526b628885848ea7044c3a9446588ca15ca4d3c4190f951a4e1528692934b2fcc68349a389c214e24d0c47f17be14d24cfc02d07491b4e17786d28e8315dc395401380261d024cec9830965266e13f825892df00ac016825901ae0e92068c0d301aa25ba011c02301a1265e28d857d0ab9264620e891a81a303441d2498f88b219fc31b8cec931315e437449878af615ba4c0c5310932138a4bac3cb051625ba10ec21d041e12b24b7c259005e0e924b5c1cf020e05ea378c5390cfe179431b86f092d334fc1fb43a7860a0e9a4b3c4e50932259a3aac4e50ea9259e29784d892c3107421388da89c3138433f495f822607744aec6ed1a160c524adc315187614da3b4c3e30ed123b600d822e8f0b14142ae476587c61d921d3c57b074d1dde10784b08ee7033c018476982261d962918cfa8ec326945ce475b8c7a1d4e2f686ec8e9b0d6c11384b08e93071c06c473f8bce1bb239ec35b076d1cde13f829e8e670ff469f82b88e632eac0ab43a78aea15cc29883a68e5b030c0608259005605e2395c52d0ae51c9e080811e8e3f1084211841511d91bc61fb850105691b6e21084231075099606f82648d9f039453946bd80c234da359c3bf1a69133e1e784ce8b1303942c446ad81f6267a0b4c1bf02d11aa61418d308d2f115c663466d807a3342333c0e11951140e2298502845b016411640bf877602fa31ac1d306dd068601e81a08c03116439845ef850a2ea22e0c28f1a4101c607880708b770374336458585d22f4a2acc57712bd12460e984908a8715dc5f8450382e61122257c173088e145c17242d180ee01e416844a187a20a2c06c448999b61d5a232c51105bd118627284db09b20a341e68c5b180a12ba206c28104811026106823e87f3303403743d5992e057a1d3c3cb051613da105c20b0e3d0da62bc857286cf015408f426984d2295456e419587120652192c0f1053d0c66172825b17a90c5e18b866714110c5e1c4895a84c703a4662422d84b612a4107822c84bb14641a08235894200c205fc339073102262628a2c80b72afc593404383e20bc42bd832e80270224033806500b6010c05f80130712054c4d64013817e0e2402d80bf0046004c11a835f062d08d612e805b00ce019413189810312076c18c823502220c94191c459035d098e032805b00ce257402180bf062e098c1b34319817e0e24032805b00ce010c19189ae846b016c11a8043017e0c5c51f831900ce01941b3c465135d0c5e1c4876886070f941fa42978cfe0f9467f4265807a150a02dc08904ba010c03280230026054c11a82970632016c04283030aa628fc132835f0de21164281832486070da414b805b010a008c00983b306bd016e0218235052e0c64034806500b6261c131846513a1016e0218089046a0a5c18c815300ca0e9c51f805b08ca270202dc29701120e9c12e80bf147e10b423a83bd082603e41ea8367081610241fc825d017e010c11a829706d2039c0da83bd063203e402d840d00f60c0c18b8c1b0c4a078c0f082bd0732060c1888d1d086d1036032846513c50fe605f825d01f202242098297077a0e9c21683d50812103451f831906a209f43c285350cfe1a2431b860d06220fd436786d90e590f5607381b508ea016c34b8765025216dc39985d503c6162c29d43a7817e02241ed875b08161caa1b4c2970046004c1af82970632010c1d38465011208d4021815300ca270414b83a9046a01941b4898886df11040bd4369836a097401e80df07b6150a195c22909610c0e2da83030b450a5e05f823500ca0a5c1fc43178baa17442db85a106070da40944297846a02240218153017e0974032899b132206d42a389bb1a92260c187826708c200f40c480df191d022605f8389011109a60c481831485049620587730245022605f838704ba0444033806502b2010c03280cf13c9010e05f825d00ca004c0108235070217bc4f589dd011200f4021898b0e7a2732044c297024a019411a825d00ce26c407c80bf070227ac13485b50b3217bc03489d300b61cfc4e682070b0a0cec4f783a913160384044429780ca08d405f83810ec227aa092c23500ca02fc1c0812513d509a611a8065017e097403389b101f201a44e98cbf13d2048c4f9856d13ed098e0118013075a0d7a11ac389017d048e0e180cd881604a205fc06b024602fc6ae806b017e2ddc03580bf024601a459880130042090c68a8b18817f08d409180bf019a098c39f830284c703340358b62846b048c05f80cd00d6054c6644195871e2e2a066c3271a9102fe09180bf00d601a457d824315ee) (ReplayFast.packedGroup 6 0x15ec5758572947b28f40c3818314a128f651e818915b129e653c8a20949b293450a4a83944a2a140c28a9695032a040c28a9294f32a540c28a82949b29e40c28a8a947329340c18a389533061c56a4a87953228a40c28a8695bf06240c38ade970f012c4e646cb8d9603625c1c03900dd2e0619d83c106e92dd601a806e96e701e403b8a3692c300bc0168960807f061401f80868b3f185c2cf4b698afa124a346c0e70d191e863d082370fb12d7e24c84e509590a1e10a828718312d661c38c9a96ab0cfc2814b51889e11a42234b4f851e09025a4c46709152cf60e38178964f070c2018a7c945f0f145174b1f877a101c5174b1d81de124a58cc3c106760dca589c1070c6916b601b85ac96230cdc1c183f306a52a7654e860695ff30bc56ecd3f1a0d0e1617b83848ad71444287817319f20bb42b54a9d8bea0afa529c163189526fe08986ec859b0e9c22242bf854e0b320efc0e303be30ac03742ab85560be415f49938af6294a49cc09b12711a062bb86809133017c60d486b80be264a230c52f08c11b3e1c7803b00dd19d636783890b7219d4007800319951cae14a829301b11c5e2bc844f15b91c561828331052a1542340c52d0ade0a4439544358a6213d42b84369822630ba0a2c1450af2223c21a8aff091e124c234842d1132221c45483e70a460da22a6c05706bd10d64478887082e21e21b4ccf1028a15e431b864d15fe123c22e846911320c0c21a8351072a0ebc43e41458af22bfc0a28369115210b42454369962205141b481cb0af215bc14881ff10e20bdc57f81db0e2e1c540fe80d909e6122c2098b12828b0514454888f0a4611a444c83e708ba2bfc2bc854d0d0210dc0b1886b114a1fac28e8cea8d03193c3408536828b05140ff887093332f9c617449f8ae20a2c24f82e3021a05ea2a6c1f30f49051623488990af2121c588854d0a36223c1f3846b08da117457f81db03e61e940a2854305ee0c4c303864d086e058c3f58ceb10d5051644387170e2a2bbc0a281fd01b105163d281db051e05140a7882b0226266454e8315048626fa589c52119d12c4629688a90a3e141457f85790a6e19fc2f287eb0aba0bcc67587a510d620ac61a8c2e95ff115443e4afb8736111257bc32d15df0a146964aeb86120c1c06c4add88d2123a529c2e914a52b6e0ee847e95af09d4139829304b12b0e03f8083089503a61b283ae814303a405044b3896612b424d835e89ab135428c4ac1893a089425645558aaa06ba54dc08315350b860ec82e0811701040454abf83a22ff2556c02b19ad2a6e19f803094fb03e40944a7b8512096252ac42f02b1290e146823c8e0f102c383416d82da111a403c03700dd1fee3fd88190842201a500c9b90816281a4eec14b0349275604d86ba938b2c9458889dc92c30ac41a0495388ae265a49ec103020a146249cc4590769219e15382a510cd246611b8952811f0bcc047829504e107de245849308d607da481c57d085a34123b9c3e51279127e185877305bd08d624f823491e31074211880091bb31041ef488397de349242dc52513a9214669f83fa8acb15942f143238aee1cac41a8472812f025c1914661854a14ac330483b8aee1c8a41bc28b0a8520d62bb854307a21caa3bbc3c908e51cf61e5834b0749008e011881a8e3f0a3c3a1422980b208a2230c49908c11c0e06b828b0d351b6e1e884728d3715ec34d466d87920e8a2b2cbef086d158e06f85990cd9008e011857713ca1ffa2afc02b005e0fc22a8c3051485140e1e483a087a7148c67a8bda870b11742b9435b8832240a011c0230ffd0b962928cf506050a7600c802f06bd097627784aa84a3116404b873c843b087441d885110b5087610e86db084e20d210ec837084a21120f7c883084a21da011c9e508b20bb4011817303de159417082e30a2e145415780810896154404b835b0e0606b20f7c3850a05008e4f284590a3a008c1ac835b03de2eec3638013055a0b94128802b043a097427741ef83de27942bd82c484a30bb415682e505be158c46e41ef804610bc0f7806500ce056a0f7c2ed06b20d6c22c8a5513ca15ec195842f055a0b9446e85310ac2158c2af837b14c60b7c0b5825107a60c8c0f7829d16a50f4e0488d0307a60362195c32b0e3e25843bb48e5961611ec5c848dd80560fc450044dd855a0b7a195c4dd138a0caa26ec9191252107c46e40cf86ee1372011c4590046033a195c8f1082e24e2067c32b13ca116417683b711ca01f404b85110ac6033c16f48e588b20edc53d807d012e28041724777923e106c472402380460eba067c777019e09441724a7b85da144c28b83f1096205bc5ea432b805e006c24d832a90a3106c4284a73874629961e483cb095d298e17082e301020ab252ec07f01020b8a52cc3d1176d0b9617682ad006205bc17242ad855a0abc0184a5580fe01f40d64a4385c60b840408511148526b64d68a0494a70c141974a438af60c145f482e30ee70a2c2b8455182e60bb44f2839d0ac215942a8877317d128fe06b847294630b7c5f28518940b15ec182857294031474156849d0a3127e602f8c228a9f13942a749f789be136c4f4c3cf06ed279628e8722939b0844114425d8a620972257c577095d0e9e17483a70af627324f1c04f01391386270853a85cb0b94170828904a9256e0ee895a8eef)) (q (ReplayFast.packedGroup 6 0x289c15e856d143902d662e8a22803f018450680b504a6285450d82bd143a08ec4bf8207005a005c00f8025000225941698a19063a0c3429882ad048628a450984bf0a32043c14c82eb06310b4e1418a1884a700ac61b8a18847700b400b8c1a840f00b41bd40b599260f345138061141a0ee40e18c4b01ee00441e38a2300f62262030c06114560a1450c40619456042408580b5047628540308107141e01dc00883b9189605a45108a2b07a20f2c5138a23037e10cc19d85a90c520e620b4c3cf145502d64b280b5097a28a205ac4f7145502ce12c8a4b04a9004613b802b18320042057c4d109a9004613b802d002e007c0128001142a09f413c8a1d1432285c008806512fe02bc15682db05a60c641218a12815f285450c8001004a09dc008827d143a007c06c8279142e00ac12982950619004650a8a2b0796288c1e78a2106760f445138279142e286413e8a1d017202d405980af04ee03dc015825504b2096c16382db1426283c103843302d2170c2e280110c0600e4231897f08f6318a1a0cc4b12ca1b3c50f834100de0e245108a29099a0dea1fcca1d038228340db813914210c061e78001050a019400a807083c7038c03741d5896a28ac1e881b1850a13da05dc27d00ce28340e082bd1a920c3c18085fd0bfe16dc62680ba819b21ac1b94001819a25fc00080c1143605545128cc1071a287a066c001019a288406a838f18e5000600083bb144603345e08a20800306c40f18a1d03aa07440ec8a0d1a32289c0008a25080604a42de86030d65000600084d683c7312c62b83f917e628446238a1500c206c413e80bb0bae323c50681d7144e11ec0f180c101a60c3c14f8a18991f311c50a806118960fe40d8827d0b4a176c15e8239001a22621fcc0cd1442035403d8a23068a0dda000cc4b188e285464780770002002450781cf03a2283450e83f9197d323e5148bf31422312c0668a21188e285406a8a2b098a0de450f8c8f04fa28740ec8a270d9e11ec6454c8f81aa03345108a2b098a0de450f8c4b188e285403081b10b4a16443674bf39896311c50a81b10392071c0e58bf31419312e07280e71895318e6068a1098af12d40668a2101aa0df2096c06f000a0dd2066cc47142a033450681d5143a09f40d881cf141e01dc0e48a1101ce018462b897f07120ef42d2861d025a323c1ba8243066e284c50d8a2918c6287a647c0cd141a07540eb84b514521d042774c57819a283409f812c91cf0e0464c412d819a28340e48a1103ae289c23d8a25091a0e1c20088e6819b0ef46238a15036204b450880e7019a102c51381d903a62fce50e8a0f1a3209f415e8077113103360968a11077a039c33a897f019a2fca096c3bd188e285460681c7039a072c4bf8a0f144e2874072840b025903361de8c47142a101c0668a11181a071c0e5897f141e2874072812c819b0e1c1de80e708fa03342de863307bd03366238a150256033462b4c7398b6287a636cd3d04b1315e15e8a1c98972844606897e819b06c40ea81d103b2283468c80cd144d311e51480d30482131c5154bd184b60a6a10ac2151419135e5e8897e842b085450b820d142600bc01380211456311c5de8a270816288426b8a2c988f28ac50c8c4b188d31460ea812e989f0eec19c8396989b00240934c4b898e28a2623cc4701e225fc1218a15018631345108c4b047931360798a1101e225fc0da805d01b60e2433a840b1706289c2c88c3b186b30d450e4c4b805e03141bf4c4787760ef451183651441019603280f101b1310612d8298987701e413d85a48987130c50c4c358ada28aa261c4c301e22fcc0738063077601ec23e8b590c5618c42d085d704ee30ae62881e29847134c05f4c1f863a286a60dc377018a2eaa609c327143530360a78a1a939327245d54bfb942e343450744c3836a06cc2618a0c97e728945e8c155143528e62208bd08bef286c09c8a110366130e6878a0e857f17dc15f44bd898612f24fec381071227f2164ca39059105b6229816c97e3061434545c1879e170426b802f06fd04ae0da840702552fa60cf8be497cf03746264be5809e047a5f1c057023d23a620c88e89623014c5884bdf983a21ac5eec00f06e52c6e58d8b39048627d2567c42d0a910596086817881fb03f42cd85970b3a16dc2df85d7182e315c0b24a83803232ca225c3e308320fda173c083010201fc17182e70ab6145c225426984d22a0a544c45718fd29e6014802507e11366288851509b129de6a58a76948f291c5678187151129260c38a488e731ce453c4bd5817a00545d54bd3830a07825e5c08100fe2f0a32bc08100fe195a5e1c2e905c52eee017802d05612ee61758bb9049e13725dcc03102ee298a233c39b08ce11125d9c2dd0a312ea62208bb694ff149453f82b2973b016465a4b978a3a146c2784b898c3219125b3cc7316312c5e07286ce962314741a1415b8242056a57bc04516212bbe59c8ac7057a2d9a4d6c1cd038e26b24c9c305106a1d042a182e90af62bdc4c94ad985f20c421b1c01906c52b562a18461095d2a661e88aee85c3074c17049e793ce2cac1218b16936b017402f806313692a5e227845702f52a562ad82708143011c05042e588460b9251cca95153228e254ac189147128d60c4818314692a4e27b83d10ae52a161458258855714a411b82aa94a3) (q (ReplayFast.packedGroup 6 0xba416f46cf88ee2392033c06717551b2e2b88a990ae505fe0bf81a48d7b06940d78453157d05fe51d817e8d67170c6388b188d1f144428a84da8d1b0f2c3c046838472138a189c1610625062e0b1818b06d211e444185e28cfb34fc53a42ab85f2328c155467583a605f2337c42314e919ae56f8a5703062912189ca9d062519a603e826e8317058c089818a8acb058c2b28c2e8c87208c3cc811310c918fe02c86828c532f5c5f1462398f629d20c5c999031517fe458835284fb1cfc2e5427b84fa09ec59145fd8a2217de285851718d9177e0848c508bb70f6c482437f83660dfa005c0e7001500fe06f803e8b8b113c5a4452b81a614aa2e1c3c10e1d05a622a81688b530ef4473459f81e22722233c44f08cd162606e8b748aab100451742818af20a022a9c07516e505fe0e7817e893f0c2c24f455185de2b5a295c3070e05135e17485508823104453e44d597820eca05ac44101690dfe06f8bd2819f033c1bf44d189a20e1c4fe44d193560e341c989fa851b0a3412044cb87c6263a261c2c3132510fe28b850f140a10fc2c2435386a621641ed8838897b15ec174871484a715ec129448f98621a52107c20f15090ed62978967151e31e44c24353907220ac427835308d221541f384bd076a21842be845d159e123c42f84e510b9123e11b848f0cd619a42ef8643048e0e4c5fb448f8a56123a25ec3b50a5a2182247c36d138d106e2968902881f07cc22b842d16d10fe622a8c7e876b1f9c1a9846910aa213c1f385230af2117429b867f0c9a10dc42e88410a3a11546758ba7105e058c3cb43538af20d4a1cec51d0ab90d4e1a9839d076a10b443043b5909e123c1ce85230a66104c0a8813b1072212429a83e3108219fc33e86370c7e2f6c42e8351071e0e0428e83af076e103c63f8bc10d1e260c500439d89160d4e22a88408317044c0c5434188a20e741ac83b484a7094c2b9431986320d0420a87f686830c643fa4329860a094c50243198842106c400430180820d4c2cf808685a70ef433a42bd836a0782148c4c7169d0a06298846b09e615ba129c57b065e0cb454c857084730d241bb4233851a327205bc02b005e0a744c88360815710a432286230c3217541b980b701560782116c3c508f210041b98b890851085e2988572842b2ed42b9420b8d1a302c61341d5820205ea0e0c04f013d05de1a4837a82d3141436c40cd968e2c841218a0a81770bcc0d440b981060f2469540b583a61dda035cd0f034901a61488d2e80730bc419840218aa61552006c0e71961000e162854702b1000600180cd12fe000450a827d04f2090c50c8a1d142e284c50d831d1881000600180b90072000c05c80008007000c1de8a210042031451583bb14460d146348a28800700340018a1500030004506802101b6030c066897f1832090450c8a2901e613345088a21042a19d2001c00d0002283401080db018a03344bf805d1432286c079831d142206d405a85a10b4a163430e86cf00d6287c0028003113208dc3378068816b01e403b8bfa80d7008406d80c5019a25fc367806f143e0e24034cc5b144100360008a0d0042036c06280cd12fe017450e81c1143200e450a82bd048628a40068a128073286450e80cd12fe30cc5098039004210340008a0d0382036c02e8c37050e28a410b8a17099630ec2c8834080cf030c60c4011890e081a006c0110b42169444c858d0bb6000c00686cf00de08e450f8389096a0de451040118042000450680db019a25fc03c8009142e049c11685b9143e164c367400180220004097402180ce286c50c802100d60004515828518ea036400e831d1795019e50c8169004302d451081d5000200845118069142e02046378c6b142a02ec0338a0d019a25fc0bb858904fa0c020bbc1b5038205da034ca2103aa03344bf8021144608cc0348a1504f2082c2c485f7141901a605a800100d20a043654021804208ca05dc0011a9231ba010c0b50002020c6358a1514420ef462581d5019a25fc02e8a2b050a03640108067141a082c50b8259060a02ec50e420b877a03344bf8c4b00ba286c18e8a1d07f20af461d85db041502d651080d704a60a7c1dc81d5019a25fc1698a15182628440718a2b07a20f2c05a8a271446187403d86bd0603307c50e40b5819a25fc1e580b485a731942ad8287186609ca129c0d7053e25941948a1a82ef05dc50e41d583aa08ce63a8a2a83ab12d451484ef03aa307c3a04219843208f20bbc3211421043e13f8bd0819b043c50c400b877a06d41c38407019a002c5ef40cd870e0332087cbd51456303450880010602043c51084c31445043e1e5828500c903360da84070199018619e8088803f06e469c4011805a007c510810f141e00441dc83c507820c645134011989601845068177144e00440e08c348023135450e82d3097a01845068253142a134450d84d5143a043c507805f002200042d185e10466286418e8d0d061a285c1638c4889ab01845068253142a0af4268c061141a004407b8899097b05dc513810f141e00b403d8a2304770f2411d4319944608ee22083a4840f0f245d44177945628640308a0d0386007c510840b002203dc1428c4b183a043c507802d005601e403d8a1714460f2c12c81770749043e5158253142a018450681bb00ee007c510801101ee312c1de87071132) (ReplayFast.packedGroup 6 0x260e0be81d103a615ca0b6c47102d923665ca88d89047139c3c1465d904619724adc31718a6233249bc38f07122d6a466c8cd071a0e4c4ff491b805a0d82474c435142215c2466cb8d071e2822465c3cf130d208e4118243126d22d645a89d2918f0aec47948b587122cc2447cb291ab22c52443c35d09a121fe1ae82ba90b70ec422d485581be303a3e6c32110fd132626482388f8f0c5c5f342138692084c11c47c3806e00d4000468993be0e044f042bb8d120aea3c1c9f507122dda3b1cc8d1a5212ba36fc4e50dbd1a266ae87828d0f114c1ce45ff82e200c204ac0950b161e941a988870ed2223a2c5c095028a0254447809511421074291853510fa1fac04d84cb110d108e28e82f315110b961478570812b0d4c1528525012a2764172879102262012172c09505ca108c2c587f30f8615e44f2458b812a1ffa172c2e5012a1f0c3f942e5812a0d4c01182e48847025440d42e5902e1e444db8804812b1a1c04a852506a60a943b182e513b2108c2c586890bfd162e17c858a8d130bac51344238a4a0b941a982a513b2108c089895b124d108e04a83530ec61f1c3ed84230a4a14dc33f863714fe0884344476386a60a9404a852513b21f7c089892a8d13216c3e64687812a197e1a985250a6e19fc2f287c1137e23fa172c0950f6614941a982a5187e276204ac52510aa14dc33f86890bca183404a89bb06a5025604a82f31306244a04ac85511fe244c48785250a6e19fc2f288e90d121834343865f0c6e108c1a98a7f04422b64172885b116a24cc3b1809490b70f8c42d8bd890ab1494465891b119a07cc46388551a11260e28e8a889237149420e8535118e026c26588c885cb108c1f282e510b7216c1a88495096123f663e89d2908f144454282d70ae11bc637888fc908b31f466182749087211c421841d1089237e48d88de92ff11a44c4485590aa0d4a3e1c7c30b1714942c547378e3e1cdc430485d84e6266c13a48098c0226344ea4175804a05d205bc027016d1fee07387fa85a7038c169480392fe126e24d8a1e8f2f01dc3cb42d785ae20220dec57d159d03f60de80fc893f034c24f43b589ca0ed205bc019016d00360dc800c8ff70ef45ac47ed90061fea32bc657138d137652e84dc8f870be43f64513934e108c3e1447f8a1e144a1a6c3051415025622986d510ba076c04a847f08ba0d32150c267054121fe0ae898318a121362c08c3c909715ec182821683df07bc211841d10fd211e211884a88972134225884687fb0a941fe4a298a461494446498382be03fc0ae468f8a2e14443a1868e82eb0bac016801709ba260c126817501b1136628584d8926f293451a8a4915a1249649b892491f323e413643fd82260ff226bc533065512860758270859b0ba42c08531060a135c1668a050ae2074c2504a278a3a0fe2512c96106bd246e20f84251235288e0698a3e94430bcc1ce4a1f86b212aa100c72b04020bbc1984a1d89322a3c19e89f69437115c2c08be087db0fb42224a19865e03cc14d435b88460d6a4d3c9a70f8923e647c8270942f113c2ae49e9867a27a235ec017012a1af250ac1d901b1284e0fe806889eb13d4508c4f301b123a608886ed06a5237e47488de941f115424941ab813611640d54a0d91f203ac198448f883a123a0c6c18d0871282e5498570846b14c411a85189403030c5d741f5802615c20f3c1f503ce2edc0098173178527f62bd83210d951b8e371899093f711b427b857493f315cc52c857093771bb408889bb1a11218617988608d072eec11c45138a26145c34149c98586264a36dc3050af6281436d8570894312440bd82af14610b3623482cc83ef115c0fb4013802612823a4c0130e91137e00984de87db004c1f6432980260ca2365c0130d95264e009899284a7004c12940b9802602e205bc013016d08d6009823480d3004c03449c780262ee24d5c01319dd26660098a5089bb004c26e472b80261caa4c8c01315d5263e0098a98931b004c54d42ad80260ab24c1c01314c525fe009899092cb004c6374905802634b2481c0131a351aa600986a891e3004c66c48e780262ef206cc01301b100c600980309163004c5cf489f83ba0c52247c45f091d07de009857903ed22660898afe910732f4224486594ca0e82311c1ff0e2d062e0c586228513096454282890ae1218604d827290bf10b439f485d85da33f242cc4691a25130e00983051796130a419c83311a6044c3da42cd940a143c22782cc869b004c1a68cf9049e0fb239bc0f30e6d2156152811113b1213e089875a9093270c23d89f288cb10ec232484184862ae241cc3bd06e51c7e179809b04e90ca6174830514ba0ca226fcaeb04a5136628a85110a2e137c38f84d890130a242fe4195832a2632401c8f11012106440143b788b20eda417c7df09f224aa411c82314ed20ae1318455075d1d2603f87489047291c0c481831465200622783f08fef29a40c48b028fcf306c00c87e68feb11f458647e79832035c1bb4799930a0d82106c20d0096019a3cbc07500f629023c0c07713f1007e23d801e85bf0bac16f43ef8f0211ca1f6c3ef07da00c23c0c5790ae11cfe2bc848a86cf0d9c5f184b08d230eb466a40f583fa03d2250c0810941007e1dd80e7003e1a420b2c1d105b2059238ac877113e0db4445470f951a14d2383c3050e07))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec1df83ef01b600f40c488dd010d015621885c3021a2b840e28a5b030a061c57c8a9f01de03cc26480551389132626484310b86043457081c514b6061c54f8103179107162648431021a2b842e1818101d62be40c18a9f02062f92086c71f0992170c0c08165165a0434060817905ba2c8c1898b37038a0efc06d8b2501e2274c02e88031875170e2e1886086df180c1b745c386262cdc0dc847b01b607841898b37037211ec1df85d10a7b1954231436f8bb20782189c53d165e0dbc4e98b170b1e1664189808b0e3d0c4e1898a5b0b862be42ff8ae103062a7c26481030bfa2f922ffc53d165e0dbc4e98b170b1a183c2fe84c9018204340bd863512dd0c4e29e8b2f0b860dbc4e98b170b1a183c2fe8af9099203040c2831315c22ccc086817b086202fa08fc049023d17f60c0853d165e0dbc4e986670e3d14f629e85fc86270624189453d8b862be40368c89166217fc29e4995821204ba2e1c0bd018a030c2e1496f886202fc59949398b2a18cc5288548920b0eec599431386262a7a447c4070e6f04cc55d462783aa2b82264c36f0bfe13245988737018a030c05e853d15f2170e4828b248a7b296c4e98035077a0fbc06d88030b36189c31783df08ea2f3c21880db0182068404385c30a79132639b80c512da2ce42648c8c8e6f2cdc39b847b10c32be441dc0f3164920260988aba90070fbc2c885888e6f1c7c59b85fd077e0fbc06d8c8b07de162238fca5b0bff03b459245fd86de274a2a4cbc1166514f654f831316650fbe59c83ef0887294c59d43ef916a0dbe0788b2486b3168c0da834b827e2aea1a0c4a917390c4e0c0818515c204041b742ad9a1e2aea13fc5770a5a12bc64e8570825b0ef407283df0c5e18742c8812c84a3146c41d42358a3a2e92107c2f9062507962a38b6081971c7c10780ca835b14bc2a440cd819a2a044f341ab9516090c4ca4171882e2faa0b7c90300260fba068c2ad0bf901fe28e8ba702de342417981ab020201fc4308227044a202203fc17102de342417981ab020201fc04d851d035a1f241ac834112720d2c16e80d11a2d06b60b78d0905e606ac080807f111e1c7c0d68251135612c41ac8031049e07920d6c71f04fe0bcc0b781ab02e214740b9844318d905c60b78d0905e606ac080807f0a3a143c288850d0e9a06b4401853d02e107966228bfc835b05bc68482f30356040403f87c9093614f4286874d0a22143c28e8171846a13ba0b7c88f0136116417981e504a2180435d86c706b2267c0d68737044a1f240b781710bfe25bc06b8c430195267e300835908b21b1c08d888f0f921cda2ffc99f068217fa447c459110f14745e64313862604446418c2e8627116404d82f31a1206b40ed83129083038c60841398afa122c22a848d0ab2294c33d814f027117be44388f2827319ec09c8ab70ab20a4433d85ef06ba12a4420805b80b60e1c4474841908223aa55bc4d111ad295e52b87a6908321044474a9d959a151c56542a18a660a8429a4a9b99ca339a54cc2f10a3a15ec5d246c38afa1b0a2a7c52f0a9d152e297854a951f1264272852f13ee301406b828f06ee259a546c2c306512a0652481b094ef2b544794a75844e195a3e4c227044a00c23e1c7c300dd144e28987c894c7018c03d83c10b4929762cd861513e70cdc1aa49ef852208ca4dec9ef13e610cc4de4947928e08dc44d4a599782300c1d746838d060dda52bc1131111294e2628d2894a30eec33b42d985b2345a526c5b30c32102c1e28bdd024508462af8210935f072c0e687409083016c2038ab7108226ba119c543046612ba524c0d718c1291e143840d04dd246e00b891a873f0d2c1cf4177919a13442a08176948b0a0c2a14a43851a2d3c2a1456f991a34a42b745a787a2169a2a5c4e50a95217647c885c9337266c2574a4180020e0439c4a3f800209a41c1873891f3127411284b08943128447c4a3d98fa0ec251dc4510da508f628d8577174d086611e855f043126364c683b2946b1f94089892e8de30d740ca409785e207c404b435b86b61bc2233c4551586119c06c4669810219a2519c0df192128c60a581511a1128be2378afa933f267c5fe4a2b879a0f3c2ba46e988de13cc3744097823a025a476c02f11d9211e3c884f910090b06016817a82b70a9437682c10222056a10dc21b108d079e1e881e6840302f410046bd85e61af23c0c1bb0f011b3e22e86ce944f13a45bf4a1f8e5609b2508c535122500e60f8803893f72eec1a549e180fe020c22449df85e2333a1e9c42507a5241e06c81fd02b10fb64c683ec86cf24f41b3465f885e2e4a2c5c4ef095914d643e865f0b16147450d84d711fe149429a867f06a60a944f084b1092a19cc4ef83e5120d278647f835113be149429a867f0c6e2f64181890093bf1ffc32f851d08a62f342c5465f8cbe21f2428c11310a226fa4ecc46d01b127562ad82748823070c2084443888627524e3ca7b04fe02ca1d3c0b5074d016e02d89e085430d644ce405180a20a824ddcd3d051110d62bd8307086924de22784690af21c5c0a9848a8f9f04bc0ac47c98fba1f2420a87ce925315ec06980d5061227ea344c9370d11247e48f892314a624a24dbccbb0ae9269e00c809c93371a0427b4823904623ca000ca3d15020002172c23d14860b92118cba3046215c24c4c30d1415) (ReplayFast.packedGroup 6 0x75c0e681d315762be45708183057900d601a8b2f08ea00ec2438b37077e033c0a889d2807700d4597847515f200ec5e0834b165e2ccc0738475000a2a7c0da826514b620ac0c082bd0ba61894627404f962e31545284035800a2a7c5978055166a00d455d80f9009e2be424681b5041606240c18a5b15c2074c34b8190809f00d455d8b2f166a0e340028a9f07e62f0446d8403166e234c24183ae806b00d409b8b2f08ea00ee31389d2806b00d422b8190806b123457c8b2f166a0e340028a9f07e6057c3db81d7000a2a7c02a81890306296c5708047013e1a5c58983ae800b00d40028abb01fe04cc4e9810d007500fe6878ae0800b00fc0028b3112da133c59d403f824200d401f804f023e274a027c04f00da057201fc14313a604345f48a5a80772f9452d400b8076078a002c0350016296c00283d9157500160278b35000a2cbc1c185c28017013c59a8005165e0e0c01f8475077a03840cb83df13a618bc099861d163e2aea002c03f001611542278005166204a406f8b330d1a2cea094c0051662013c080c3871669037e01a805500161a4452d803f089e013c59a847507820cec08089d302662aec0a1840715f20dcc0da80df0caa187c43581850b72175c570812b0cb6075417d81d1165904061e0803500aa002c3488a5b0b121654319812c80170014598804f166a00d402a83bd070e002c317862b0b220404599812914b616244e9813302862aec57c8407036a0c4a094c3a90381002e0028b31009e2cd41c383bd007e11d4005812913a5002e0028b31009e2cd401f813302862aec4268af9001609dc192412d807e11d4094c0e507bd04060278b35070e00d401f84750c3a164458c8407111e2aec4e981310b122be41698a5a800b013c59a833d000a274c0998abb0c62180c4754005800a296c080810d809e2cd41c985890b2a18cc2c985d701ba00d401f847507be0efc1dd8b37166618d40418ae1164a0dfc0868af8800b013c59a803500aa07041d48b33077613244e980e50726067c317862d0b221894002806e82030cf40278b3500aa03dc07f810115762b840dd812d14b618c409485bd0c660ab40cfc03500aa07040278b35007e11d4072839303d104b619e80ff1576040457081bb01ee013c59a803f08ea18c409485b70b7217542c9837f15f2050c4e983930b11013e01f812d009e067c597833d0a9a115426a419f825a052c4e9819707761522027c03f00aa00d40e08455025a013c082cbc1075d013e0cf8035009e04b419e8be3180604143cc419f806a077a096c055007e00d40a589d308ea2cc445a83bd01ca065c597819f025a0f7c25a862f0b222ce42c48b8314b62c3c4f18455095209ac4cb84ec833f065c59780e5006a00fc23a805519aa296c6458588832f00fc23a80cf962e315433b4035806a296c0cf803f08ae033c0c8c5790925033e0c88b2f006a296c0cf80cf15f1064601a8a5b033e2be40cb8ae10366060401f847501ce07842ea85d90b2218cc0c8859d13a622d45c181e9161e0144592459d83222cc41de803514b6067c57c803f08ea0604073814b166a0e1c36342ad9982274a0f4c3a9120a0f7a0c8c33d006a296c027807d167218fc082871f006100d601f8457030202141568b2f0b3a274c0c88af9006a22d419e84d50a9906462ce8181007e06440f481f915c220244e980dd00ba01d43f68737077a0eec2a48b308fdb274c06e85971a451cde0dd85b30b7e168460b8d1f04ee0bfc163830d16591b1e39b8655836a0af420383130ba116761568b2f099301540a5813302861952156c2ad01ba037c26489d2855b0ab459a814b0302199c4e942ad8b3a2aec15686c715c200fc23a83910b12164c2eb837f02622be2363c13313a50ab6156859d807e01040c08475010e16742eb82bd0bff07cc57c454f8b12037465243d981fe2f921bcc27701b10d0e1e880d8864b0c9459243138c3216cc1b9800f02510b4e073805503820ea459983bb07be18bc31685910c4a078c002c005072d00d60738035194d0a6e073862f0b2216245c18a5b161e077e6148b2480af0f3405a81d318462cca01fc0570296274c01f8b2f007617fc58b858d0b1e184c0a38b33178227cc59841478c1e313a067c5ff0302065c57080770366052c073805513a6017401d8b1703be16342c9830f0bae07841ec85a104ee0a7c592403f807e015e59a867b065500fe0a38af9026a2aec0da814b13a6015c59888b505a6102c59b88f31662038c2178223095213942a2853f161e2e0c2c785910b32033c5998d03016a296c01f8ae0819f298c13b8b3b0ada2a4a02bc05712da0d0c0678be31806126449e852f065626ca082c10502060cf44b68312819f015c19e835f08b21b1c08d805706860cf41af80550062200c5d5807f019e271459a80550536035c1bc854f0fd9033e19e80550c7e2d5c14d80d7050a033a401c05706861c7c31f8c03085e14bc50e471f816e018459d465599820572318c403190e2cda313c939162d180e02a838d07262cbc4e98057175517fe1c7814b13a517f65b385888b87101c47544c982862be21f7c4a913890c4e5e2837a838b04ec55d410d877e2cec4c78b3680ab1c7c1898b3710762be40dc847b077e0fbc06d83df0c62175c0f0810d153e20ec57c8055018206040c28626821b0c4c59b883b15f2)) (q (ReplayFast.packedGroup 6 0x1c52d800f025a2be2003c03d001e2be40028a9f00122cbc0038ae100ee06cc02b8011008e017c041805504ee03640ec8b2d04f62c9412f89a704a900460028a9f001e2be40038ae1036601dc023805f00220eac0048b2f0106015430081a905da015c13b80d903b22cb413d8ba31675015e1c083bd066e018c07380450b4218441aa4007808e00441d5800712da015c0cd855d090a02d202bc05f00aa020c02381d301b2110431a8675002e02741858174808f00245978381077a003c57c80e7166e015c0dc847b03c20f7c0c0862f0536187402389d280bf00440048b2f07020ef40078af901ce001454f83c907362cdc02b81b908f607841ef8181030618ac5708a4d12d62aea008c00f15f200245978005153e0154073801101aa0ee41e48b3700ae06e423d81e10302060c131809f15c2274c00b8b1702f61634218853c802300f402f800f000e001400889d304c6028403884810176110433640718022274c050826300be003c00280b50176114c1d14011877a0024597833700c6004402f845d001e2be40738005153e01141ca8b17199a163430c85bf0b52149c0388475016a2b8403b80fb0366060c08a8167034e160c5cc83e7054e125c5f6407180122cbc58b85930bae0ef4031805f001e2be40738083000a2a7c02a803b01b209dc0388ae108820e8a038c0770366060c420405f801e2be40738b37077e06e423d805703c2060413189d30012033c5974057807a002459785d50b222c5c4e9861d166e011e06f85a88023002459783810079003e01e8007038a0ef4003801100122cbc00789d3162e16342d9859101ca017402a8123166e121c05a80b915c209dc03b81bb0b4900460028a9f01f20712007c151000d00260038005153e340c52d8bc11662003c0708189030e2be4570815113a622d43e1858d02762aec5268011166d001e08f8a5b00be011c0038d01165d001e02b818100be001c5708009166e06fc0028a9f01f62cd461385ab0b662c9c55d820b00e1015e02b811f14b6017c0238009166e001c5708b35000a2a7c02a809f07522cbc1c6847707e60264214842b080614cc01a8abb0a2604dc0c18af88133001454f80fb0c8e19145df85b3184e2c9c0c1809880af002459b8b351662100402b88ea80bf00240928b368013001454f811f14b62cd400483a9165e017c4e98b170b1e184c57b803c80bf002408f8a5b07522cbc59a8005153e017c5988af70c22185430c862f163e1fec04ccabb00e304dc57c405f8012047c52d805f013201c4592405f800a2a7c59a811f14b600241d48b2f07e601141c6800715c203ec02a805f013a060461385b10c2e0d5a02fc005153e2cd41f98045071a011c4e98b170b1e184c1ab40098012006c281400996aa2cbc1e48005153e001c57080fb023e296c59a8055013e060461385ab0b7e002457c83a30862059c05481bb0b5a2aec006c13713a500260028a9f166a001c57080fb0366082a003c007166e00240c0813280132cd408f8a5b000e2cdc1e484410f122cbc0028a9f00122aec07c8c270b56186458f8a39166100260038b37020e1992003c11f14b62cd41ca8005153e11dc053812903262be40dc80ab01ce07842ea85b7164e2aec0e78007165e0ea402f83a0800f039c23b81b903c217542d785d101060e540028a9f00aa309c003800900be0de40064129814e047c52d8125008e2cd423b845d000a2a7c13183a9165e0fcc3e2848d026e2aec0ae8b2500e22cc2053c11f14b6049459a8477077e001454f818104c60ea4597804507e60e3405383df0c5e18541ab40a7966a047c52d8181072a049413183a9165e0e340028a9f008a309423b83bf02c2029c05280e715f22c9409b825f18522aec5918b0f0806082420883e9031904964e980e5024902ae23c8005153e0cd419f8345165e2cc41f98383080202aa08fc005153e047c0958af8823f001454f811f15c2061c007411f823e04a459b844117822cc41e4800f03022c4c5db81431575047e09883c7166a001454f800f030e2b8409b8abb023e28e459b411f81c20efc201811e82bb2c9c5e3855482632cc459a8005153e003c0c0818715c204dc55d8143040e2cdc23b81308287001454f847502622cdc099c4410c6a00b412b4131877a070c086412d800a2a7c095c189001d04a64e980dd024b2cd40028a9f13a600dc1c98477077e0486645806e80bf2ccc1e58b3a80af0e1c01ecbc11661003e02b800f000a2a7c01e8b3500be274c07ec0551981017e1c9854e80af003c0028a9f007a015c4e9854f116a322459c8061006a12bc2174057800a2a7c0a88af9027e2aec02b8b31077a0484599805f010f06d4132405f8106038423a847b166e0f2405a8ae100be001454f803d00aa021c1f580fd04ee28545964121877a038401e833b010e02fe2cb80858c1e0e5a02bc00f02a22be409f8abb036a001454f8c89166e11ec132400f965e003c1c08b3108862ce2007cb2f0116165c307866713a6001454f803d010a003c59a8121166200d45e088eb16660ec40a880bf11aa1ed422f81a500ae2cda090ca5d0115003e045859b0b5e03841f98c27001e0c0208fc075000a2a7c02a80f90386307453e82770b6a1d242cc81a115f1043607c812481ff03e409140df8802102c1a58b34806b00d419e8c0305020dda01dc005153e) (q (ReplayFast.packedGroup 6 0x1c220b3c07700ea1de41a981670d6a249c0898ce70eba1cec2e586390255059e28d857b13bd058e2288bcc8247048c1a9415f89ba0b04171415b85720d4a0a3c38704d1050e4ab891700fe2082099c1cd068504c6552838d154104b6177832d04b61c0a095c41717f1027604e87d882530a34206832c824f1aa43654125824a106420f88e2824b247421288ea824730bc45c4121898a047e64384ae82330a145224117846e21ea08acc2d1171041e17989da817702ec5af410188ae288207ec67d0dd903ee284847e81a3020406840f98812291a06fc58101bd03de2288a2e81cf0bcc55a40e583a20b62071c07510a903860fc81e681bf030410040cf82260f940b18565070a0afa05dc4e5151e126c00f40b99232228a055c2c3044502a62bf82c30a95029e14c8b60813f12445d9409d8226249a04cc2b701320a044bf84690af2085c509871681331c5c04c809d08d21d04311809512ad02760fe8099056e11a42bc844f013a01a41e7848b085a24dc0a88822813b072c04c809d061621642878b51089e11a42228365095e02640f98b3d013e053c513409f91e6139c48d8194813b113c23488590a1e11141b284af056e15e406c84670b8a054447984e70de1026631184690af2113c04c80f3013e0e741758d270aea0a142348579089e07cc0f68cdd0139027e65089b6813b112422288830a1e15cc16a839c8133147431184690af2113c04c8449088a071c2878573042a0b5450b409988d20264257893709de2d5a04cc3cb09ee188c2348579089e1a0404a8365058a122c0a888f709de1e0a042c3cd1195020e2bd8d4680fb2a3c5af407189ca06b202fc45519d501761438c0704d9015e52b882c80ab148c387400184d20e3400040478a3a1b62022c51d00fe008c50d8094807f08dc003403d893212ac62d83b4807700ec40d8829110a22343b484190eca1e8c34a81110136132c68481f3113900ee04a852510360bbc46f803b08b2026c0f881af0a72044433f87610c6e112a01dc8df105e0d4a01ac1130fad007e3aa8b5f076a016462940118586001a007c4551421003612085310e8500160028b7914d22d2c5798ac70776038413c878080131b3c3fa88e4800f001c5998009165e0ce400289d301ca0e3c3524009808a0032002c0fd000a2a7c597800700122cd41f9838d147a234a004c00902a22be2006c00d00122be40088137116900360048af90022003c072800c801f001c599800f16622c64310859500122be40088005153e201c006400f966200d459a801100122be400f803d026e274c1c58005153e00dc02a81c904060ffc202800716660cec1e0806300f6003c072803b165e01bc20e84150b1a163c30c8599177e2e040978d0f002e03dc57085830232092c24b82a914b6161c339869113a2178c2f886d302b6222201ecb31006a2cd40048af90022001c59983c108ea0e1c006803b800a2a7c01b80e5024100d60048af90276004200fc00915f2004409d801f166200d40c0800915f200440e4812f01ee2cd41ff840513a60e2c0028a9f006e001c599833b00c601ec33d821d01ca01bc2c6858f0c32160c5df8b81092e0aa408b85870ce6105420c85e30be2056c4514035801217fa00fc00915f204dc008cb3100122be455d8011003e101c0a88b34803f00440038b331662007c58c800915f20544080403185b629ea00fc00716660cec1e0861b0c4a0e5a008c9d3116a001454f8037000e2ccc598833b0782039403780850b19003e0038b33162e051c2c64009825a296c004805d11f90026004847b01ce001c59983c3037201ec0028a9f007a007c2d285a3182216dc2f0818103062b840188b31001e22d455d80111a9d00c601a8b2f067a00c455d803b167500c602a812d14b600d45978053013a01f4083896b174200c432b82c705b608146248b22807b00d4597803d157600fc007804593d22cea007cb31008a22d41c3800e808b001c599833b0b2218740738005153e20e4008880713a500fe0968a5b006a2cbc029807d001211ec07381b908ba001c0028a9f00aa17540f08181030602743488ae1164a097c133810712d60fb410f8444807b09dc004847b01ce06e402a8b25167600ec2db85d5185500ee0028a9f01f200d45978009024627a45984035825a296c004847b000e2ccc02788fc8023037c004400f827e2cd2004c00716660eec0048b37001e2cec01a8b2d036e002459a8b37000e2ccc03d8005153e015400889d3006e038c0f1803d0b2609ec2eb801308fa00ea01ec05d1812078a005c05d0722038c604800a806b2cdc02a812d14b601f44738b3a802304b4008400f966a0e341c38b2f19122cc2004cb370012003c09688b5002331f452d400f800a2a7c59b800f13a600dc071806f0b1a16fc2d980071666002459883c100c601ec0968a5b006a2aec07c81b5024e168400881d303b22b8459682ff034d00d659b812d14b600245988005153e003c4e9803701c601bc2c681d7002206cc01f401180fa001c59983c100c601ec02a85a104ee03641e88b3a801f03f40038b3300122cc41e0833b165e003c2c7801106ea018c03d8b1701ce274c1ac84b504ee338459d4011800e2ccc0048b310676186c007c005153e01143098354801300d41e683770036323402a8c89165e10bc2bb854b1756274c1c788f2800f) (ReplayFast.packedGroup 6 0x4ee052857b0a621414287840d001a2d3c19880d70aea07fc5db40918a6214b44ac82c5007e2d3c2778b7e80af14b4298895902761e9c11b87e10122088402b85e90bba091209dc52d08ea04ec459891f125a193c04885e70442015a09dc12d022622dc0c58934825b044c57f8d0710da1d4c31e40a5816214140528163013204a629688d8817314b419540b18a0a02940b1809914220884058884314fe07ba058c505014a058c50882210162147c03d80b902520d4c38788ae822b04541a941298a0a058c508822708a614c42bd850d0a22143c525870314ea10f421d8727049a096c2ba833109ee053c0a98a2b069e12a44ad8833156502e6052850502c6284411080b100f615ec298851f0a2223b405c8a4b0e06195c21d825b009615d41988a2d02a617ba05cc83f0e1e22b2058c5050af61572056c3db11e502962bd85050ffe11442ae40578566015c15c407b800a15ec2988129000e14142ae845110fa11442968531046e2564508822114fe0d4a03ac113015900162bd832f03fe15ec2988129000a228401f89508087252c11b889c800b02c4298852d0af604a4003807b014a0cbc19681db0a0a157426b800509d202e409d8b7a800b15ec22e85750a6201d40f5872b079628ac0218511012204b412d826702fa03845bd813b00090386254885a800b2bbc5638b77000a2de4534840b13ea1e0c2fe40b989d22bbc44a848f111902c62bd807b065a11742ba8285143102964ac89470172117c05240ad95ba0ae2052c03f112101ee296853109de01ea048c52d0a6214342c5407b96fa159c5bf40798af610d437480d880ef15ec2b884f509dd01d65e580c880e7281436d82e905c101a61778272808b13841a9403186d60dc44754013802600c429b80130a4a148c38540318cfe00c4022877b110e1934034876f08a21d1a034c07700f61222022c077002619fc2fa85c900ea1b8436280690a6a1b0436882d119ce1b24022869880d319fc2f2822105661b02018c095002701a400980310d9901a601886c1014a00c4034816b0db901a60528031013201e4368403186a600c40398069002601e43a889270e5e059c3258cde80f301dc03a8ce700f2172c38685e7137d01e603b807b00ea0382018c07300d200c403b807b0d621ad43558cdb0c9e179c056407380ee01ec03985cb0b8e179c5f7848900d200c435886fb0ea2044c376870c80e701a4018807700ea01cc03c86b10df6339c3a840738062004c03b80750d4601cc377407980621ae403b807b09121d5c32985fb0f0e146c03b807500f2339c37382cb0dd60bac1fc86f480d30d4c009807700ea024405880690e5e339c089827c80d30244034816b99be07742e6860b062901a604c80b1012201dc03a816b0bd61734034416b813226fc49340b181321c4404880130e0a1c2466f81130b9618e4683870a812300c43c3857701221a7c28d8ceb08a21a9a048c091014902b634e82b30d5e088431c83e3082a19845ec849506a212c435b40a580621ae2048c09100ee01d404c8353014a249a048c0910f0e01dc03c8cdf0b8e17cc16882cf05ee1bdc66f85cf0cc61d0422e86f9082a2b6a048c031002601dc03a80910d45029654d82d081231bbc16885f90b9a01ce673872e80d3339c49340318f0e004c0b68031004600c428d8181014a02c4056807300ee01e4296857702d629940b880910e8212bc1188ae7190a27ec0348ad3074a10c423d836f08c502460b8816b14ca00c4296851b02e605d42a189fb00ee01e42a98073030611c4281809101b20a1457141838e7a2eec12b417580ee01e40b8803102e615b457441738aee14b4118417182d602d43a0868103a20c320b5c0310aee14b403b807b00f205ac1188ae482d700c40b585770a36066c0ce855c82d715dc296807b00ea01e41188a60806301ec03a807902e205cc018816b02ea29843cb87410d022afc015825882eb29940b5817302e2146c0ba85530a5a08f43a080e5073d05d60b5803102e625d4257416b806205cc0b8807700ea01e40b581d303b21e5c51b89750a8505ae0b981710eee11cc03a807b07a229ba018c25102e201d403d817500f229841278797006205ac0b9832282eb29cc0b9c2f30a3615dc667417181361d1a0b6c16d05e6254a0b6c6c112a60bb403b807b0da21b2416885f90ca2336c04c86d68027004c20d878681c3336c3258ce6802701dc03d8075002603840b687710eb2336c32786530c72173c3808ce70d7e1b940b881111a0e1d9a0b8c01301c205b40f88d090e9505b6039807700ea0b0c0b686fb0ea2264c39082d10bf21734673876d0e8a2a64358416d858615fc03981670ca617ec0b682d1132605ca0b6c1670c9e190437c86f30dee117c0b8816d0df905ce0b3864f0c821c6c38e871908be05c4392816d8a961dfa0b3c07700f6336c5cd874e81c3004c3bc876b0eba0f9c039807700f610e41a986530bf60b444e488b8802701dc03a816702ea1c04009872905a217e42e680e10d7e339c3ac40e18efa0bc42bd8686802715ec1748305087e1d9c0c186bf02e615ac67c816d05c615c400980e10979060e380807700ea1d6408989a519cd05d60ba83db0de505d628d857b13be05d434c8a3b0d4d05d603b80750306063c0ba85ca8307044c1ed873482eb18e42f38d6108261bb415a850107ee)))) (q (q (ReplayFast.packedGroup 6 0x5640888571024a06c429d87750cfe08842f2815a801300ec29985310a1a097401d850d0a6202042548533180610bc26b80090ace2e4a004c03b011614342988081007232041498c39052a043c177813b061e2d345388b8f16862e4413c8063078a012403d8b8500122c2c0db80e280930c743e640398076022c286853101020bbc4438533009209c427784ab075a049401c85690cbd00e62bd808b05de00e45064049807614342988081000a010c2958c14800b00ec2bd808b110e0bbc0218305024a01cc288850d0a62012400287070b0a28ac1d3808104b609840418039029e054c0708a710f8e2822039c03b01160c142bd82ef008628144fc86db00e6288c5e78d4303a6145417180ff01a2043c150408b80761ffc54c8125108e0d4a040c5330b1501ee193807a80f315cc1e8857080ef0a0421a830510962f2c06f89d880ab1cac14a8054807700ec489405588da2662021c0550132010c4928a1104420202021c0550132010c03c8a2900ee0bbc238846f0af611441a98a910f0a249439585390cfe1794045822104da09d4049899103e9022e616869310d1020641f8693114901e61a9804300ee01e402a8a11044229fc45240798af611445e689e10a12141407b84470ae6261c4c882951a22032c396407780aa206a021c05510360154174830505ce28a40588a0508e211bc22e857b0ae201dc04c872b1a86076c0fd81530266049403c828f09d62d0c4d0804280ef02c41294055813214cc21780810af614744ef853300aa0ba418282e70dfe02c42b98471087601dc0fd84bc80ab049404c851d0116058c29a822100aa14740b18535044223fc4d1835281170494299808b044226741a8880506a61fe427c83d30f19022e092818480ab0d6c3d587bd00aa1e52040c1250af614744ef818705de221c0b18ac10a6a0204045830505be05945e1408b830e15ec560851d02c614d404089df01162d9418e8b7a81170bbc2bd80b116f615cc00e846f08e21cac250833081030bbc2bd825b01020a2453d80a481030204177857b060a09340458d4301620d340fd88e8830f061c29a898508a229645c7881f0ff20db44054189902e0f6c3fc4187844206161a986930fd505960b282dd08c9060e4228c7d10b905f608980fc82eb0f6c493404788aa011a07fc2270e9a14d2009c5310ab6126425680ff002614d42588cc30af6260c5af817302ea1f9207fc57b064203cc3658571156a327a009c531093212c422a835116be156c21a851d02fa03fc009417d8a6212640b984b1095a330c2bd898302eb14c42bd82c90cba0c74263857082e714741b340138f26004c3fc87b9084e249a07fc0ff04e5004e3c9853b10220a5c402400d82e60034009417385de142c5e68515096215ec2888517098605cc1d689bb04e505ce5eb829d0561004e28a858a801b10d41778ab50af614442858517001a004c0b9821b05ae28140ba8d4303f604ca0bacb5f0a2a15ec258817304360abc2888a050a2e142c21a800d002613cc1778845156a2f344fe872b03ae11b40ba8be314a905d622c853511b105ce28a84b10a2e142c21a800d002613cc177884516be2ad45e6851104da01a44fe82950e561a444cc81d708da068c52a401385de2ad42bd85150a2215c4271898705ae0c241e68a1e8017004c0054171802630420b7c46b02dd05b647c8a7a82d70b6c0bf416783a2074c3a041378a8e0aea095c52d135e11b42468547037903fe636855f04b1029e4a18577085a01c43b18a4301fe24cc09580a711de270440740a7883604ac2bb842d00e223bc44b836d02ce029a095c52d0aee10b403886c311de04ac44b836d026e059e20b8880825715dc080842d00e2290c47789c102cd03fe2bb842d00e21d8c296841b053229240808a4f024e283c48085770a5a049c2168a0f11de03fc20b88fa81ff14b4361842d148623bc0b3836d167e23bc1b68237104e22043cf811302562abc31e81490bda03fc12182b882cf23bc42988970fa624840aec9bf022625a209bc1e516c503fe5018547140d02fe00385471681022e4d6808280931444383852b0a620c142bd84f70aea0b8434d4033806603c45ab403398fa29a45d58cc100922dbc555803316fa02fc5bb808b0b3603fc5bd815103422c0a07fc33707e60e0c0ae822d158e04dc58140bf80662df45d58049002e330463e80bf01fe2dbc5558b7b07e629a40b38137158e2c9c2da8625177e1ab457981c702f62f042188b7906720f0c1cc416795562dec5348b03037211e413240bf975601245558cc1003631f40a887f7017e0dda07fcbab0036059c1bb403398fa33045d58017003601240198aab16de29a40c087f7030e054409b81cd15e62dec563817b0c6a10c45bc8c8716ee0e0c20386b280672eac00d80ff00660ddc5bb40ff879a03fa0b3c181198231f405f80ff80662dda045c61d0b6e15545bd813f01fe2b1a019ccc116de0cdc5d5803318fa29a404583810b3618541aa40bf87722dbc53483c716f20ce405f808a827714c4146813a821b14c42968959046e04342b38166821b1444381824d1496343c29682ef00f604ec052857b0a6215d427b80d5077228ac0ea810d0662053c0a984ef062e2d0c55e85c3168104362968531064e13bc5a28abd15fa2d0455381c308f604320b3c2ef0a5a04ec29884ef168d) (ReplayFast.packedGroup 6 0xdc01f8948806f029c01b403f807e0252023c94107b623ba021c01100bd00fe004803f128a00fc0048043102501160028328808700fc0048909007e002442b87d50086011c4a0889b12461d6c49a40438226248a01fcd61085a00de00583db00160d4c3e88893124e05744984031871a002a008c0110a3a146c27889708023147428d84f1002200c42cf8962802300c4283850500222e5c4fb896300362eb2008c0370062147428d8d2909da25e44b18c7d1902004201bc0310016147428d803709da258c0788cc3175625dc00d837b12f20e0c4be815512e500de5cb80310a0e141426d89cf12c603c45d5801b0fcd00c601b8bc10aae00fc01884d4807f2e5c01b8bc100da002c28e851b06ba2334217847512f6013c4bb40378a3a146c01984f112f100ce1c4800a80632c441d740118016155c28e8963070225dc1ae891b016e01344c6400b8022002c47a4011808602ec479400b8ff223cc005807f11ad002e25a8043148600440198037046e001c2a388c1008615dc29684b50a360aac1a9803900160bdc2a188e300621ea44af88b8806333ac1758a0b004e0a2c24f816505c5002e04c88ef008623cc11b85290a5a12d4152803905fa0bec475876307ce19c424a817311c61eec11b89bf10a2044c2f48aa3154a25742ee80310016091a01bc0430aee14b428d882510ea1e6c01b8877013223bc067886319d6115443940378f3621bc01f889e8067004402184b5148614b42ac8223037a05540a6815311d600cc0228037046e209443a88770f36012408981dd035500de06d89d7154e2bf4595803700de03b42c7856314bd011602180110a5a06f411188eb006615640aa84b514860334110804505ee150c024823718ea2caa024c82510ea21dc03a879a808b0c4401fc6070bca0d4c3dd8879137e238a019c83110de232445f884f0f5d00460218d61085a004402188f3153212d452182c3000e08dc4394011808612d45218033104a08dc00840338086130c25a804314860b0c01988eb007e1e6c43b889910c5010e00988f6807314a4188860517e900ce0ba8875058600e40548032807302b449340339486001c11b892707b62382013c2eb19c500763b98436802b0554019400580260014021852d028a20840b480908027002404a40058026001404a401386a614b405c80130072009c40c89110a5a228c282807f002a0072013c027008714b448b403b915224fc51a875a804f14b441080130a5a141403f88a90122058c0138056807314b4497401d8fba05f44a040138a5a24b400981290a5a14c44ac88a7046e24ec4a7850509d2207400e894508be009c391809b0ac203e45a2402781220c14086401d8a0a00560b18090802714b449d894f025a1f8448a852d1176229c2828459103a2f3410788ce801f14b45468d6102a2009c00780150446323400980390952007201cc52d148603244fe89c4804f35842a380aa804b04dc0ca401391e600546b0800f191a0b0c0094015895e003c4cd83cf0e820c7c00a8d6102a2007615d88d6802b1d0418f82231ac2054400786810482349c1f784ea801f26bc2bd8435002a12bc3a084f30636349c18f800f0446152c07784c510fe23ca00ac4350a5a35842bd8015183200742b88ad5063e088c266815114ee0d8c15d401d886a005460c8027135e007200ac9af0072150c00a801d83f613d200ac52d1ac2146c2bd8027002a009400e82b10446152c65c84c502a2231a01cc435135e14b418d8d27063e07ec00785a7044612fc2bd854b11e63584009c15110fd003e06c86a10dc50026004803b00721264298851d008a14640458887000a003c0098435182a003402382810086089c512823911ae29e402a8688808b022c01d8887000a003c0098039086a30540068047050214741138531144a0894158802500aa1a0c34488d6807300ec045857b000a221c080800f008a004e045803b110e001400782270af604041778043060a01dc6a18929052a043c0af400983fe001600480050076022c17780130442060a009c125001201b429d86850bba0922006cc7d19022a52004c125009200e4183808b001a30e4190831d000a0bbc0048013022205fc0ab40138076002454c853b0cfe18dc2f280050086048c1ed88ef0cde22ac617883c8013010c01c80490af60034002800913060c1c61c8321063a0c24299842f07aa299c57889f1158a2c0406e8bf10b75003601d8005009200242bd80430a6a2a644c1800d0a662672006c03b0a6a2a640458295110e010c348806900260034040849d138d012601c80050076022c44382ef009214d41368275075a05b2024c06301160bbc01d82250d4200e40028887008629ec13880491322024c22d404981160bbc01d8039000a018c02e8009010a0124022c221024a148429d867f0bca01141a982b30e1e190a031c533007615ec04582ef00c60ccc112803900ba1a841848307001200144438a7b04e2023c0d180d9010a0124039814109de04945b2407382b214cc217406380720c7c2998125085e2d4a024c4f3130100e6004808b0af60bbc021803913f20cc201cc533085e022c14980090af615c42b98079000a00ec443851d008627e423980c703ae056401c8961009214d454c83ad002613da024c51d094e24f43e440398012010c2bd89f9007615cc03c847303ae)) (q (ReplayFast.packedGroup 6 0xb6c0834023802615fc178832f06660a0c5ff801300ca15fc178833318ce008c1ae809f0a5e01140548036813f01941ae809e8047029c00980650836025c1af8023002614b403740a780261b7c00982f10afe0ccc633809e814700dc05383650019025e00980170afe0bc4197811d18a2055a032c0130afe0bc4051833318b20cbc141823518ce35040328081012e14b40548003006d029e6468036804b004c2bf8024814b31f44ee40a3802615fc03440a1814227fc0058a06814301c40198b8a813f0df401b409d802614bc2728a1d0ea90266120823f01a631da02cc013180a30645af8a8280af004c297805700b20252048c0331599023e0478b7680f3085403c8bb109a5020e023808280f301e4269400d801a01c44de408f806627d2046c00b00e227b2045c2ed0122008a044cb090066272a005c3810015021e1eb800a80ef0e1c005407587ba002a038c38f001501b61c1800a80cf0db4005405b8842002a02cc43107e101362188bfc80131134004404388e2002201ec46f001100ee2298008805f151c01e4029813a0d4a00ec52d015e2192009c01306a600bc00e8955007624ba00ec0130132010c468857b005e00a4002801d009a22f2014c0130132010c468857b005e001400e88bd05d20c14045849f0051013606580770699010e009804d00b225542bc89170086208202cc01306a600bc3f288a912be24ba026c013117a013400e8954809b004c45e8353005e24bc51a8aff127d00760098099001215e41a9802f0fca0074497402f8026050a014c57b141500960528008803b0014067401b8daa0022006cb6d16d610cc576400380de0d82000c42d0016000402680290cf6000c0fe814f02560074296806f004a15642be80bb08d6049c06c830b0a860a4402d4003809a00b4017801d003619ec6b08001025604bc04c840f02f61564006857d141e2f8c05180031986019c00580b900e201643c6879d13821e3a02cc1470e71013600e80010cf615f4207812b00b2283c1af804d014d016602c800d1ac219ec005855905220a6400e8025029e016a030c4a300910166207800d0cf6009400e85430016016452180610afa124c006867b004a000400e854300160164521806108aa0d7c02684af08da00740534061829e32dc02d40598afa0034038881a803b00042ac8061067a047a000c0010ab219ec296812b0176103c025846b190e02a45298029005a150c058812f0616241a000c5590cf6003404c852d0afa00740058c7d0292053c529856f0a860a0409080a900ea00a418580e503ee283c000878a803b19ec0a7800d103615f45078b6908ae123422e806d0132016400b8d61001a028433d80090a5a01c40a48bab010e030c0b08a0b05ee0074329860d06221fba043ca3f001501b65b4857d141e19ec0958a9708ae0034050800b029228fc02cc00d0f2100962ac867b001a14b45568c01045612a402c804b029e01b44008b68801b003421680250ab201644768c87011212ba02cc57d00e21d8a006c42d001a012c0128059085a1564254822f013214b4055404b89a2002a006c025085a19ec2ac80990a5a15f423a820d029e012c5078b69091a04ac22b8263015608bc03884a5095215bc0058c81184200340b9813d0186036c0478a0b013e29040468087070e0e345828ac915ea29ac34581a0810f2d741c08a6d160e021c54e408f81863584542827e811b04c43ce82370f7d00962168025011a03b407980f1018a030405e811903ee2da42ad8273014e1d8c62d808e814f002c2be8a0f09a22f5c31487ce811b009408c842d1ac20a7a012c52d004a09bc4ea808d10be0264236816e811b00944ea857d085a2c7407a8025804a19ec063855b04da19a4095808d019211ac05d408d804a19ec063812b08aa156c136845704c6029c04c80c301d6023405680cd01a225ac097802b021202ca068c0c70ab6115422b826d04c600940538d610cf61564075808d015a000a066c5590cf635840668002815b19ec131852d17ca040c05640cd8cf614b42ef80ad8016018c05640c981b2240c41b40a78afa01c41ae808f80160a042ac852d09a2131425f84cd0a8603ec16b8048804b031c22b845509021a04047800b04c60264296857d0ade029c012805306ba0324259408f818e115c22a8263013215f41408b5f06ba023a063c42d018d03262a389c4811f002c2968025011e032c054408f801600943b1852d00ea03240478547099a2712064c4f7098a17044f340c7881e0264296873f08da11ac064857d0196031c00540cb85d6127a064c8f116d1031e63e873f08d615646b0852d13de02a402d40bb827212ba05cc57d141e0d72058c7630cf20482008c011139902be00889fa813f004404f40ad802205da055c011042102a60088682814f004410c40a58022277a04ac0111789024e008821281230044544408f80221a3a045c0110599020e0088bcc81030044391407b802233aa03ac011047101ce00880ae80df00444b0406d80222e1a034c011174d018e0088cb880bf004449e405d80221d0a02bc011069101560088c5e809f00442ae404980221462023c451001100fe1ed800a806f0aec0054009807e23bc0048037008e08f42ed404791de00fc1ed880c807f029c004c009012a00fa004c009007f242402380110af200dc5d38812806f) (q (ReplayFast.packedGroup 6 0x940898529046e26fc2f485eb0cb218ec25c84bb09fa214403683f68017018c0058791000200341a980250002257c40b400b8002002c006c03f0fd1002e25a8051000201c4001800b007e0192005c0af046e000401582ab16520c643fe80811171001602d8b288007000c002805706a6104c005892b01fa00fc00080af12162054034802280170014000803f113900160128005007e005c065800300ae104c01b800100160d44181863d0c1a00d40448021002a06d44da8353005a007c03a803d10f6021c089831105f605c2002c0250006015c0168005002e00fc02880cb00ae00041a9800d022600a43e587a100ce02fa006c00106a6032c02b841301fa1c545584005800602bc000800513ca005c017800f01a613dc07040078002031a001c003001a011c02b8037020a002a001c003001a011c057807b00020622001c011001a011c02b8037015e00140178003000e013c02880790166010c067801300320ecc02a89e680330014057807900de015c01a802d1a0608ec00e8353010a1e943d687e305f200e2001c005015e0044006804700ae00d4016891b15062e74001828900a6013c059826f01a205e400e87de8023006401283510032015c01a802d003602bc0068069002100660028057006a00b400d802f015200dc0054011800a00bc054807100ae104c000803b003202dc110801107c20fd431e85ed007e045201dc057006e00ec11489e68077014406684d9116201ca006c057006a00dc01680af000a0034005835d053a010401d801b144200bc0378071192a001c17289e68083015c01b802d004a1f0400f811306a5003602b80cb001a001c489403d807e027a017c0d701aa024c0624007805e001a01bc155000d00d60a98006806702b4003402d829a001a015c06b000d00860a08006803f26a40198ab0802f007c24d807c802b02444dc400d89e60f34060400b800e012c03580a0801303740d84007802e001c0108009002a0104275800b07de00da004c041000e343c00b802b0cca04bc06a802d006e2f041bb8347001a0022016c007005604bc00b80d100420d044e2402b802e008404e80070212042c48d8095006d008600b80070042029c02084c1099a00ac38980d300b200da015c05d0092034c4ca40218132001a00bc007027e00f200ac37b06fa00b406a812e801700f400380d101ba04bc389837d0212023c01b80ab00c1001e01f8007001602c400b84990106005404e84ab01ae0a3c62d80bc802f20544858459007a0bcc518809b009e135402f808e802b038c602809c800f02c400a801700a2001a00ac00b08b2005402080eb00a2036c03889c5095203a401b4015807a02c4005814b02a231f401081a5002a030c1208007002e020406f86bb016a02ea00bc03f022e243200acc7d034a03945d580171982308463e8021034a00540d283b7005606bc179803f0ff900ae01d89d50116013200ac0dd00e225940838044801700f405880d9002a0324005814b0cf20dec064803d082600fc046803706a6249c3998be3044200ac01a823f1635002e06c80b1002a032401e841301ce001c01f8353124e1e840658aa900160ff438a40c9814e126404181731555005605880d9007a0444076849901060274255801500b203240ab40ed822202c40738007007e0d4c49381130f4103ae275804081cf02c4120823f0186032400c873081b302c4063c03f129902c6058803c80f3031c06a80d8801f003c03c40138232004a072c1670025038e5af8012817f02fc009407d80fa004a017c02f0025007e00f801281c3003c13f801281bf003c64240dd801e292206dc23d002503664cd801281a3003c62240cf801e2622066c00f0466004a065c763002503260078a00818f003c10a40c5906a004a060c4af002502f64b3801281771d0400940b98a86004a059c00f05e902c62168012815f15dc00940ad8a82004a055c53f0025029e2978012814b003c3d840a3801e21c204fc00f1185025e00788c48127003c1864085801e1eca041c4e5002501c6007829880d7151c0094065801e1fc2031c00f0fe5017e2a2801280af156400940519486004a022c2f3009d00f633d8012806b004c29f84a300bd00060008012804b004c000803f124d003e00982c3001d008e01a8926803b19ac543400f807e004c00080230fb6004c01282ef0002011445c8353124e14b46b084130afe044c0678369010617ac007863b065e0ccc1fb82f7052a0f841f182bf003a0584004803d0ebe137a012c0130002205a011c1f100260194011802506ba12a4111402580260bc42bf833300ca008c0288c81065e06046b08041004a04d403540418446004a012c013006e294c0128c8d190e11844764025804a01c45b84025938627ac4c589b1109201040da8a328047004c04f806500460bc42bf8333052a039c1978283004a013c0d18157195e015c2968085006d015e5eb8c50804b004c04f806500460bc42bf832f014a046c03180930da60664012829d0aa1009600982f10afe0ccc012809f065e0a0c6b080370446028c29f85f700ad024e01182f104e5018e178802304e6004c0118d6105e215fc197809f014a046c04b8065050e0b5c1278b1b0a7e018c0498036814b06bc0d2815702d6041a04fc01305e215fc1998023052a0cbc6b0814b18fa2eac05281af0d7a) (ReplayFast.packedGroup 3 0x2001c0018083000a00fc4a84005815e0034002800b001201a404b400d800a002c004807f084600f2004c009000200141a9800d007e0292004c0a3000b003c00887a5000212d41a9800f00220144001802b046e12d401c82f701721f6c012800900090046005801100fe108c01f890e8023003c3ef800b01b6244a007c353001600340128113096a003c17b801119060ad2008c02509f6140427f83110c0e182431b864907ee01dc25b400f815e00040018033004a044c00782b50546009c01f8866801f000401281130bca181c00783e3113e222a007c5eb0c760fdc01883fa801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20558 : (runProg 6 (evenMask 217) (s20558,get4 s20558 0) p20558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u56 (R u54 (R u40 Z2881 40) 54) 56)
  have u52 := (R u56 (R u54 (R u40 Z2890 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,Z6863,Z804,Z804⟩,Z2194,Z3611⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5465 u91 91) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z7060,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2481,Z3860⟩,⟨⟨(R u65 Z418 65),(R (R Z5717 u38 38) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u63 63),(R Z7449 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2947 57),(R Z4307 u90 90)⟩,⟨⟨Z652,Z6714,Z652,Z652⟩,⟨(R u40 Z1819 40),Z7769,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u126 Z3306 126),(R (R Z4696 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z6894,Z864,Z864⟩,Z2253,Z3651⟩,⟨⟨Z296,(R (R (R Z5490 u53 53) u91 91) u117 117),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),Z7099,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u121 Z2548 121),Z4068⟩,⟨⟨Z493,(R Z5763 u106 106),Z493,Z493⟩,⟨Z1640,(R (R Z7566 u52 52) u55 55),Z1640,Z1640⟩,(R u57 Z3020 57),Z4391⟩,⟨⟨Z692,Z6741,Z692,Z692⟩,(R Z1920 u117 117),Z3382,(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z6926,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2336,Z3719⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R Z7241 u24 24),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2643,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R u76 Z582 76),Z5821,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z7616 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3106,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z6782 u24 24),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1990 7),Z3443,(R (R (R Z5008 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z6976,Z1108,Z1108⟩,Z2423,Z3763⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5667 u100 100) u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1496 u125 125),(R Z7322 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2664,(R (R Z4231 u22 22) u50 50)⟩,⟨⟨Z599,Z6002,Z599,Z599⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7714 u24 24),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z3243 127),(R Z4602 u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z6832 u24 24),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2083,Z3519,(R Z5045 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5278 u22 22) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z6879 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2204,Z3616⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5471 u91 91) u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1169 71),Z7068,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2490,Z3864⟩,⟨⟨(R u65 Z427 65),(R Z5730 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1589 127),(R Z7472 u52 52),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2952 121),(R (R Z4331 u91 91) u106 106)⟩,⟨⟨Z663,(R Z6720 u24 24),Z663,Z663⟩,⟨(R u40 Z1825 40),Z7799,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3328,(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5321 u50 50) u90 90) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6899 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2264 u12 12),Z3670⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),(R Z7130 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2602,(R Z4082 u106 106)⟩,⟨⟨(R Z515 u12 12),(R Z5772 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1650,(R Z7584 u24 24),Z1650,Z1650⟩,(R u57 Z3033 57),Z4415⟩,⟨⟨Z701,(R Z6746 u52 52),Z701,Z701⟩,Z1957,Z3390,(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z6933,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,(R Z2345 u125 125),Z3727⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,Z7265,Z1461,Z1461⟩,Z2647,(R Z4199 u22 22)⟩,⟨⟨(R u76 Z586 76),(R (R Z5833 u53 53) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1701 65),(R Z7636 u24 24),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3118,(R (R (R Z4540 u38 38) u53 53) u117 117)⟩,⟨⟨(R u71 Z736 71),Z6789,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2018 71),Z3452,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5425 u50 50) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R (R Z6999 u28 28) u52 52),Z1116,Z1116⟩,(R u127 Z2430 127),Z3791⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5674 u50 50) u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1530 126),(R Z7342 u55 55),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4256 u90 90) u91 91)⟩,⟨⟨Z625,Z6206,Z625,Z625⟩,⟨Z1770,(R Z7741 u28 28),Z1770,Z1770⟩,(R u127 Z3255 127),Z4622⟩,⟨⟨Z788,(R Z6839 u28 28),Z788,Z788⟩,(R u57 Z2100 57),Z3568,(R (R Z5215 u22 22) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z6886,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2212,Z3632⟩,⟨⟨Z288,(R (R Z5479 u91 91) u107 107),Z288,Z288⟩,⟨(R u71 Z1175 71),Z7073,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2505 u104 104),Z3881⟩,⟨⟨Z440,(R Z5736 u38 38),Z440,Z440⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z7512 u24 24) u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R Z4343 u91 91)⟩,⟨⟨Z679,Z6731,Z679,Z679⟩,⟨Z1833,(R Z7849 u52 52),Z1833,Z1833⟩,Z3353,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5340 u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z6910,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2295,Z3692⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z7156 u52 52),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2611 u118 118),Z4091⟩,⟨⟨(R u76 Z573 76),(R Z5789 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1656,(R Z7590 u28 28),Z1656,Z1656⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4470 u38 38) u100 100)⟩,⟨⟨Z705,(R Z6754 u28 28),Z705,Z705⟩,(R (R Z1973 u104 104) u118 118),Z3420,Z4984⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5388 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,Z6938,Z1060,Z1060⟩,(R u126 Z2382 126),Z3739⟩,⟨⟨(R u71 Z329 71),(R (R Z5648 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7294,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2652,(R (R Z4215 u22 22) u106 106)⟩,⟨⟨(R u76 Z590 76),(R (R Z5843 u53 53) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1712,(R (R Z7690 u24 24) u28 28),Z1712,Z1712⟩,(R u126 Z3200 126),(R Z4559 u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z6807 u24 24),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2023 71),Z3469,Z5029⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5439 u53 53) u91 91) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1126 u118 118),(R Z7032 u52 52),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u127 Z2443 127),Z3833⟩,⟨⟨(R u71 Z366 71),(R Z5691 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R Z7358 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z632,(R (R Z6526 u24 24) u52 52),Z632,Z632⟩,⟨Z1782,(R (R Z7747 u28 28) u55 55),Z1782,Z1782⟩,(R u127 (R Z3259 u125 125) 127),Z4643⟩,⟨⟨(R u76 Z796 76),(R Z6844 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z2131 u106 106) u107 107),Z3574,(R Z5240 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5296 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z6890 u24 24),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2245,Z3642⟩,⟨⟨Z292,(R (R (R Z5484 u53 53) u91 91) u117 117),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7080 u52 52),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2535 121),(R Z4055 u22 22)⟩,⟨⟨(R Z464 u12 12),(R (R Z5754 u106 106) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1634,(R Z7524 u28 28),Z1634,Z1634⟩,(R (R u121 Z2964 121) u125 125),(R Z4375 u100 100)⟩,⟨⟨Z685,(R Z6737 u24 24),Z685,Z685⟩,(R Z1897 u53 53),Z3373,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z6922 u28 28),Z943,Z943⟩,(R (R Z2320 u46 46) u61 61),Z3710⟩,⟨⟨(R u7 Z316 7),(R (R Z5568 u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7216 u24 24),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u76 Z578 76),(R Z5800 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1666 1),(R (R Z7595 u28 28) u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4486 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z6762 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1977,Z3427,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),Z6952,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u126 Z2394 126),Z3757⟩,⟨⟨(R u71 Z333 71),(R (R Z5661 u38 38) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1485,Z7299,Z1485,Z1485⟩,Z2660,(R Z4224 u22 22)⟩,⟨⟨(R u76 Z594 76),(R (R Z5864 u53 53) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1744,(R Z7698 u24 24),Z1744,Z1744⟩,(R u126 Z3206 126),(R Z4583 u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z6819 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u56 (R u40 Z2038 40) 56),Z3475,Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5450 u53 53) u91 91) u100 100) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z7055,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2461,Z3840⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5708 u38 38) u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z7413 u28 28),Z1554,Z1554⟩,(R u57 Z2940 57),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z646,(R Z6646 u52 52),Z646,Z646⟩,⟨(R Z1814 u100 100),(R (R Z7757 u28 28) u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 (R u126 Z3293 126) 127),Z4667⟩,⟨⟨Z800,Z6849,Z800,Z800⟩,(R Z2160 u58 58),Z3595,(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5270 u22 22) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z6865,Z808,Z808⟩,Z2196,Z3613⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5466 u91 91) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z7061,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2484,Z3861⟩,⟨⟨(R u65 Z421 65),(R (R Z5718 u38 38) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u63 63),(R (R Z7451 u28 28) u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4316 u91 91)⟩,⟨⟨Z653,Z6715,Z653,Z653⟩,⟨Z1820,(R Z7780 u52 52),Z1820,Z1820⟩,Z3317,Z4702⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5313 u90 90) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z866 20),Z6895,(R u20 Z866 20),(R u20 Z866 20)⟩,Z2254,Z3661⟩,⟨⟨Z298,(R Z5492 u91 91),Z298,Z298⟩,⟨Z1235,Z7100,Z1235,Z1235⟩,Z2589,Z4071⟩,⟨⟨Z509,(R Z5766 u106 106),Z509,Z509⟩,⟨Z1643,(R Z7568 u28 28),Z1643,Z1643⟩,(R u57 Z3021 57),Z4396⟩,⟨⟨Z696,Z6742,Z696,Z696⟩,(R Z1921 u117 117),Z3384,(R (R Z4960 u50 50) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),Z6928,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2339,Z3722⟩,⟨⟨(R u71 Z321 71),(R Z5601 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u76 Z1439 76),(R Z7250 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2644,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1695 65),(R Z7628 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3107,(R (R (R Z4500 u53 53) u100 100) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z6783 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1992 7),Z3445,(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5419 u91 91) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R Z6985 u24 24),Z1110,Z1110⟩,(R Z2425 u63 63),Z3764⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1497 u125 125),(R Z7332 u24 24),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2665,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨Z609,(R Z6022 u52 52),Z609,Z609⟩,⟨(R Z1763 u106 106),(R (R Z7716 u24 24) u52 52),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z3244 127),(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z6833 u24 24),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u57 Z2086 57),Z3563,(R (R Z5047 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z6883 u52 52) u55 55),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2207,Z3618⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5474 u91 91) u107 107),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u71 Z1171 71),Z7069,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2501 u104 104),Z3866⟩,⟨⟨(R u65 Z428 65),(R (R Z5732 u38 38) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1594 127),(R Z7484 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2953 121),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6721 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1827,(R Z7801 u52 52),Z1827,Z1827⟩,Z3333,(R (R Z4926 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5323 u53 53) u90 90) u91 91) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z6900 u55 55),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2268 u12 12),Z3689⟩,⟨⟨(R u7 Z306 7),(R (R Z5532 u38 38) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z7135 u28 28) u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2607 u118 118),(R Z4083 u106 106)⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1651,(R (R Z7586 u24 24) u52 52),Z1651,Z1651⟩,(R u57 Z3034 57),(R Z4422 u100 100)⟩,⟨⟨Z702,(R Z6747 u55 55),Z702,Z702⟩,Z1959,Z3412,(R Z4968 u38 38)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5383 u90 90) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u22 22),Z6934,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R Z2346 u125 125),Z3733⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7274,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2648,(R Z4200 u22 22)⟩,⟨⟨(R u76 Z587 76),(R Z5838 u50 50),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1703 65),(R (R Z7650 u28 28) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3119,(R Z4547 u38 38)⟩,⟨⟨(R u71 Z739 71),(R Z6791 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2019 71),Z3454,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5427 u53 53) u91 91) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,Z7009,Z1119,Z1119⟩,(R u127 Z2435 127),Z3792⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1535 126),(R Z7346 u24 24),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4259 u90 90)⟩,⟨⟨Z628,Z6266,Z628,Z628⟩,⟨Z1771,(R Z7742 u28 28),Z1771,Z1771⟩,(R u127 Z3256 127),Z4623⟩,⟨⟨(R u76 Z790 76),(R Z6840 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u57 Z2102 57),Z3569,(R (R (R (R Z5218 u22 22) u53 53) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5290 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z6887,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2242,Z3633⟩,⟨⟨Z289,(R Z5481 u91 91),Z289,Z289⟩,⟨Z1210,Z7074,Z1210,Z1210⟩,(R Z2506 u104 104),(R Z3927 u100 100)⟩,⟨⟨Z459,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z459,Z459⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7515 u24 24),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),(R Z4352 u91 91)⟩,⟨⟨Z680,Z6732,Z680,Z680⟩,⟨(R u40 Z1836 40),(R (R Z7851 u52 52) u55 55),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z3355,(R Z4935 u22 22)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5352 u38 38) u90 90) u100 100),Z35,Z35⟩,⟨(R u20 Z919 20),Z6918,(R u20 Z919 20),(R u20 Z919 20)⟩,Z2310,Z3696⟩,⟨⟨(R u7 Z312 7),(R Z5549 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7168 u52 52),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2612 u118 118),Z4094⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5792 u53 53) u107 107) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1658,(R Z7591 u28 28),Z1658,Z1658⟩,Z3071,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u7 Z707 7),Z6756,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1974 u104 104) u118 118),Z3422,(R (R Z4987 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5392 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z6939,Z1070,Z1070⟩,(R u126 Z2384 126),Z3741⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5653 u38 38) u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1475,Z7295,Z1475,Z1475⟩,Z2656,(R (R Z4216 u22 22) u106 106)⟩,⟨⟨(R u76 Z591 76),Z5845,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1734 u38 38),(R (R Z7693 u24 24) u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u126 Z3202 126),(R Z4562 u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z6808 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2024 u104 104),Z3470,Z5031⟩⟩,⟨⟨⟨Z194,(R (R (R Z5443 u38 38) u91 91) u100 100),Z194,Z194⟩,⟨(R Z1127 u118 118),Z7037,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2449 u107 107),Z3835⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1546 126),(R (R Z7360 u28 28) u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u127 Z2868 127),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z635,(R (R Z6562 u28 28) u52 52),Z635,Z635⟩,⟨Z1787,(R Z7748 u28 28),Z1787,Z1787⟩,(R u127 (R Z3260 u125 125) 127),(R Z4650 u50 50)⟩,⟨⟨(R u76 Z797 76),(R Z6845 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2151,Z3589,(R (R (R Z5243 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z6891 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2247,Z3644⟩,⟨⟨Z293,(R Z5486 u91 91),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),Z7088,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 Z2541 121),(R Z4056 u22 22)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5755 u50 50) u106 106) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1635,(R (R Z7529 u28 28) u52 52),Z1635,Z1635⟩,(R u126 (R u121 Z2992 121) 126),(R Z4383 u106 106)⟩,⟨⟨Z686,(R Z6738 u28 28),Z686,Z686⟩,Z1899,Z3375,(R (R Z4954 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5361 u90 90) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z6923,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2325,Z3713⟩,⟨⟨(R u7 Z317 7),(R Z5575 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R Z7217 u28 28),Z1355,Z1355⟩,(R (R Z2638 u52 52) u55 55),(R (R Z4108 u53 53) u117 117)⟩,⟨⟨(R u76 Z579 76),(R (R Z5805 u50 50) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1672 1),(R (R Z7596 u28 28) u55 55),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4487 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6764,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u40 (R u7 Z1981 7) 40),Z3428,(R (R (R Z4998 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5401 u90 90),Z88,Z88⟩,⟨Z1103,(R Z6961 u28 28),Z1103,Z1103⟩,(R Z2396 u106 106),Z3759⟩,⟨⟨Z334,(R (R (R Z5663 u100 100) u106 106) u107 107),Z334,Z334⟩,⟨Z1487,Z7300,Z1487,Z1487⟩,Z2661,(R Z4226 u22 22)⟩,⟨⟨(R u76 Z596 76),Z5958,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1757,(R Z7705 u24 24),Z1757,Z1757⟩,(R u126 Z3209 126),(R Z4594 u107 107)⟩,⟨⟨Z758,Z6822,Z758,Z758⟩,(R u56 (R u40 Z2047 40) 56),Z3501,(R (R Z5038 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5457 u38 38) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z7056,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u40 Z2463 40),Z3854⟩,⟨⟨(R u1 Z392 1),(R (R Z5709 u38 38) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1558,Z7416,Z1558,Z1558⟩,(R u57 Z2941 57),(R Z4283 u90 90)⟩,⟨⟨Z647,(R Z6666 u52 52),Z647,Z647⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z7764 u28 28) u52 52),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 (R u126 Z3294 126) 127),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R u76 Z801 76),Z6856,(R u76 Z801 76),(R u76 Z801 76)⟩,(R (R Z2161 u46 46) u58 58),Z3596,(R (R Z5256 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z6866,Z811,Z811⟩,Z2197,Z3614⟩,⟨⟨Z247,(R (R (R Z5467 u50 50) u91 91) u106 106),Z247,Z247⟩,⟨(R u71 Z1165 71),Z7064,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2486,Z3862⟩,⟨⟨(R u65 Z422 65),(R Z5725 u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1583 127),Z7461,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2949 121),(R Z4319 u91 91)⟩,⟨⟨Z654,Z6716,Z654,Z654⟩,⟨Z1822,(R Z7792 u52 52),Z1822,Z1822⟩,Z3319,(R (R Z4714 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z6897,Z897,Z897⟩,Z2256,Z3663⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5495 u50 50) u53 53) u91 91) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z7103,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2590,(R Z4074 u100 100)⟩,⟨⟨Z512,(R (R Z5768 u50 50) u106 106),Z512,Z512⟩,⟨Z1644,(R (R Z7578 u24 24) u28 28),Z1644,Z1644⟩,(R u57 Z3022 57),(R Z4399 u50 50)⟩,⟨⟨Z699,Z6744,Z699,Z699⟩,(R Z1923 u117 117),Z3385,(R (R (R Z4962 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5375 u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z6930 u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,(R Z2342 u125 125),Z3725⟩,⟨⟨(R u71 Z322 71),(R (R Z5602 u38 38) u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7253 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2645,(R (R Z4195 u22 22) u91 91)⟩,⟨⟨(R u76 Z584 76),(R Z5826 u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1698 65),(R Z7630 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3114,(R Z4523 u38 38)⟩,⟨⟨(R u7 Z725 7),Z6785,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1995 7),Z3449,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5421 u91 91) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R Z6994 u28 28),Z1113,Z1113⟩,(R Z2426 u63 63),Z3787⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5670 u100 100) u106 106),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1498 u125 125),Z7337,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2694,(R Z4247 u22 22)⟩,⟨⟨Z620,Z6030,Z620,Z620⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z7728 u24 24) u52 52),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u127 Z3247 127),(R Z4614 u107 107)⟩,⟨⟨(R u76 Z785 76),(R Z6835 u24 24),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u57 Z2089 57),Z3564,(R (R Z5052 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5285 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z6884,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2209,Z3619⟩,⟨⟨Z285,(R (R (R Z5475 u50 50) u91 91) u107 107),Z285,Z285⟩,⟨(R u71 Z1172 71),Z7070,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2502 u104 104),Z3868⟩,⟨⟨(R u65 Z430 65),(R Z5733 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u91 91),(R Z7486 u52 52),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u121 Z2955 121),(R Z4339 u91 91)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6723,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u40 Z1829 40),(R Z7813 u52 52),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z3351,(R (R Z4928 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5325 u90 90) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),Z6901,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u76 Z2287 76),Z3690⟩,⟨⟨(R u7 Z308 7),(R (R Z5536 u38 38) u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),Z7145,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2608 u118 118),(R Z4086 u107 107)⟩,⟨⟨Z519,(R (R Z5777 u50 50) u106 106),Z519,Z519⟩,⟨Z1654,(R Z7588 u28 28),Z1654,Z1654⟩,(R u127 (R u121 Z3045 121) 127),(R Z4430 u106 106)⟩,⟨⟨Z703,Z6749,Z703,Z703⟩,Z1968,Z3413,(R (R Z4975 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R Z6936 u28 28),Z1051,Z1051⟩,(R Z2347 u125 125),Z3735⟩,⟨⟨(R u71 Z327 71),(R (R Z5634 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7276 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2649,(R Z4203 u22 22)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1704 65),(R Z7683 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3120,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z6796 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2021 71),Z3456,(R (R (R Z5025 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5429 u91 91),Z141,Z141⟩,⟨(R Z1124 u118 118),Z7018,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u127 Z2437 127),Z3823⟩,⟨⟨(R u71 Z363 71),(R (R Z5678 u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1536 126),(R Z7354 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R Z2716 u84 84) u100 100),(R Z4260 u90 90)⟩,⟨⟨Z629,(R Z6410 u28 28),Z629,Z629⟩,⟨Z1773,(R Z7745 u28 28),Z1773,Z1773⟩,(R u127 Z3257 127),(R Z4627 u50 50)⟩,⟨⟨(R u76 Z791 76),(R Z6841 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u121 Z2126 121),Z3570,(R (R (R Z5231 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5292 u22 22) u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z6888,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2243,Z3635⟩,⟨⟨Z290,(R (R Z5482 u50 50) u91 91),Z290,Z290⟩,⟨Z1222,Z7075,Z1222,Z1222⟩,Z2507,(R Z3931 u38 38)⟩,⟨⟨(R Z461 u12 12),(R (R Z5741 u38 38) u50 50),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z7518 u24 24),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),(R (R (R Z4354 u53 53) u91 91) u117 117)⟩,⟨⟨Z681,Z6733,Z681,Z681⟩,Z1871,Z3359,(R (R Z4941 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z922 20),Z6919,(R u20 Z922 20),(R u20 Z922 20)⟩,(R (R Z2316 u46 46) u61 61),Z3707⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5555 u53 53) u107 107) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7173,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2613,Z4095⟩,⟨⟨(R u76 Z576 76),(R Z5794 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1659,(R Z7593 u28 28),Z1659,Z1659⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R u7 Z710 7),Z6757,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1975 u118 118),Z3424,(R (R Z4991 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),Z6942,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u126 Z2388 126),Z3750⟩,⟨⟨(R u71 Z331 71),(R (R Z5656 u38 38) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1476,(R Z7297 u28 28),Z1476,Z1476⟩,Z2657,(R (R Z4220 u22 22) u107 107)⟩,⟨⟨(R u76 Z592 76),(R (R Z5848 u53 53) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z7694 u24 24) u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u126 Z3203 126),(R Z4570 u106 106)⟩,⟨⟨(R u71 Z748 71),Z6811,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u40 Z2035 40),Z3471,Z5034⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),Z7038,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2454,Z3837⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5698 u53 53) u100 100) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1547 u90 90),Z7370,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2869 127),(R (R Z4271 u38 38) u90 90)⟩,⟨⟨Z637,Z6602,Z637,Z637⟩,⟨Z1788,(R Z7750 u28 28),Z1788,Z1788⟩,(R u127 (R Z3261 u125 125) 127),Z4654⟩,⟨⟨Z798,(R (R Z6846 u28 28) u52 52),Z798,Z798⟩,(R (R Z2157 u46 46) u58 58),Z3591,(R (R (R Z5248 u22 22) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5301 u22 22) u50 50),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z6892,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2248,Z3645⟩,⟨⟨Z294,(R (R Z5488 u50 50) u91 91),Z294,Z294⟩,⟨(R Z1232 u120 120),(R Z7096 u24 24),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u121 Z2542 121),(R Z4063 u91 91)⟩,⟨⟨(R u76 Z477 76),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1637,Z7532,Z1637,Z1637⟩,(R u126 (R u121 Z2996 121) 126),(R Z4387 u107 107)⟩,⟨⟨Z687,Z6739,Z687,Z687⟩,Z1902,Z3376,(R (R Z4955 u38 38) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5363 u38 38) u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z6924,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2330,Z3715⟩,⟨⟨(R u71 Z318 71),(R (R Z5582 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z7225 u52 52),Z1358,Z1358⟩,Z2640,Z4114⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),Z7605,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3102,(R (R Z4490 u50 50) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6769 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u40 (R u7 Z1984 7) 40),Z3430,(R (R Z5003 u38 38) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,Z6964,Z1104,Z1104⟩,Z2401,Z3760⟩,⟨⟨(R u7 Z335 7),(R (R Z5665 u100 100) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1490,Z7303,Z1490,Z1490⟩,Z2662,(R Z4227 u22 22)⟩,⟨⟨(R u76 Z597 76),Z5962,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z7708 u24 24),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4595 u107 107)⟩,⟨⟨Z774,(R (R Z6829 u24 24) u28 28),Z774,Z774⟩,(R u56 (R u40 Z2049 40) 56),Z3512,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5460 u38 38) u53 53) u91 91) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z7058 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u40 Z2472 40),Z3858⟩,⟨⟨(R u1 Z398 1),(R (R Z5710 u38 38) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1559,(R Z7421 u52 52),Z1559,Z1559⟩,(R u57 Z2945 57),(R (R Z4291 u50 50) u90 90)⟩,⟨⟨Z649,(R Z6694 u52 52),Z649,Z649⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7766 u28 28) u52 52),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u126 Z3302 126),(R Z4687 u50 50)⟩,⟨⟨(R u76 Z802 76),Z6859,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z2162 u46 46) u58 58),Z3609,(R (R Z5261 u22 22) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5275 u22 22) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R Z6867 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2198,Z3615⟩,⟨⟨(R Z269 u38 38),(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1167 71),(R Z7066 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2487,Z3863⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1588 127),Z7470,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2951 121),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z657,Z6718,Z657,Z657⟩,⟨(R u40 Z1823 40),Z7797,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z3321,(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5319 u90 90) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z6898,Z909,Z909⟩,Z2259,Z3665⟩,⟨⟨(R u7 Z303 7),(R (R Z5497 u50 50) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),(R Z7105 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2596,(R Z4079 u38 38)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5770 u53 53) u106 106) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1649,(R Z7581 u24 24),Z1649,Z1649⟩,(R u57 Z3032 57),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨Z700,Z6745,Z700,Z700⟩,Z1955,Z3386,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z6932,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,(R Z2344 u125 125),Z3726⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,(R (R Z7255 u28 28) u52 52),Z1447,Z1447⟩,Z2646,(R (R Z4196 u22 22) u91 91)⟩,⟨⟨(R u76 Z585 76),Z5830,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1700 65),(R (R Z7632 u52 52) u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3117,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u71 Z733 71),Z6786,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2016 71),Z3451,(R (R (R Z5017 u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5424 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z6997 u28 28),Z1114,Z1114⟩,Z2429,Z3789⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5673 u100 100) u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1499 u125 125),Z7340,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨Z621,Z6074,Z621,Z621⟩,⟨Z1767,(R (R Z7739 u28 28) u52 52),Z1767,Z1767⟩,(R u127 Z3254 127),(R Z4615 u107 107)⟩,⟨⟨Z787,(R (R Z6837 u24 24) u52 52),Z787,Z787⟩,(R u57 Z2095 57),Z3566,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5287 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z6885,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2210,Z3620⟩,⟨⟨Z287,(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z7072 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2504 u104 104),Z3875⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z7491 u28 28),Z1606,Z1606⟩,(R u121 Z2956 121),(R Z4342 u91 91)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6724,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1831 40),(R Z7828 u52 52),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3352,(R Z4932 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6902,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z2289 u100 100) u106 106) u107 107),Z3691⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),Z7154,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2610,(R Z4087 u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5784 u53 53) u106 106) u117 117),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1655,(R Z7589 u28 28),Z1655,Z1655⟩,(R u121 Z3046 121),(R Z4431 u106 106)⟩,⟨⟨Z704,(R Z6753 u24 24),Z704,Z704⟩,(R (R Z1971 u104 104) u118 118),Z3415,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z6937,Z1054,Z1054⟩,(R u126 Z2377 126),Z3737⟩,⟨⟨(R u71 Z328 71),(R Z5641 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7293,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2651,(R (R Z4214 u22 22) u106 106)⟩,⟨⟨(R u76 Z589 76),(R Z5841 u50 50),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1706,(R (R Z7688 u24 24) u28 28),Z1706,Z1706⟩,Z3121,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u71 Z742 71),Z6799,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2022 71),Z3458,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5431 u91 91) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1125 u118 118),(R Z7026 u55 55),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u127 Z2441 127),Z3830⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),(R Z7355 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4263 u90 90)⟩,⟨⟨Z631,Z6422,Z631,Z631⟩,⟨Z1779,(R (R Z7746 u28 28) u52 52),Z1779,Z1779⟩,(R u127 (R Z3258 u125 125) 127),(R (R Z4635 u53 53) u117 117)⟩,⟨⟨(R u76 Z795 76),(R Z6842 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u121 Z2128 121),Z3572,(R (R Z5236 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z6889,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2244,Z3641⟩,⟨⟨Z291,(R Z5483 u91 91),Z291,Z291⟩,⟨(R Z1229 u84 84),Z7078,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u57 Z2522 57),(R Z3939 u107 107)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1633,(R (R Z7520 u24 24) u52 52),Z1633,Z1633⟩,(R u121 Z2963 121),(R (R (R Z4356 u53 53) u91 91) u117 117)⟩,⟨⟨Z683,Z6735,Z683,Z683⟩,(R (R Z1894 u38 38) u53 53),Z3372,(R (R (R Z4948 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5356 u90 90) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z926 20),Z6920,(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2318 u46 46) u61 61),Z3708⟩,⟨⟨(R u7 Z315 7),(R Z5557 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7204 u24 24),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2634 u52 52) u55 55),(R Z4099 u50 50)⟩,⟨⟨(R u76 Z577 76),(R (R Z5796 u50 50) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1663 1),(R Z7594 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u7 Z713 7),Z6760,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1976 u104 104) u118 118),Z3425,(R (R Z4992 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5395 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z6944 u52 52),(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u126 Z2390 126),Z3756⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1484,Z7298,Z1484,Z1484⟩,Z2658,(R Z4223 u22 22)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R (R Z7695 u24 24) u28 28) u52 52),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u126 Z3205 126),(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z6816 u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u56 (R u40 Z2036 40) 56),Z3472,(R Z5036 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5447 u91 91) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z7054,Z1129,Z1129⟩,(R u40 Z2459 40),Z3839⟩,⟨⟨Z387,(R (R (R Z5703 u53 53) u100 100) u117 117),Z387,Z387⟩,⟨Z1553,Z7404,Z1553,Z1553⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z644,(R Z6622 u52 52),Z644,Z644⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7752 u28 28) u52 52),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 (R u126 Z3291 126) 127),Z4666⟩,⟨⟨Z799,(R (R Z6847 u28 28) u55 55),Z799,Z799⟩,(R (R Z2159 u46 46) u58 58),Z3593,(R (R (R Z5249 u22 22) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z6893,Z859,Z859⟩,Z2250,Z3647⟩,⟨⟨Z295,(R Z5489 u91 91),Z295,Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7097 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 Z2547 121),Z4067⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5759 u106 106) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1638,Z7548,Z1638,Z1638⟩,Z3018,(R Z4388 u107 107)⟩,⟨⟨Z689,Z6740,Z689,Z689⟩,Z1919,Z3380,(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z6925,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2334,Z3716⟩,⟨⟨(R u71 Z319 71),(R Z5591 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R (R Z7238 u24 24) u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2642,Z4115⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),Z7614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3105,(R Z4494 u100 100)⟩,⟨⟨(R u7 Z720 7),Z6772,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u40 (R u7 Z1986 7) 40),Z3441,(R Z5007 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z6969 u52 52),Z1105,Z1105⟩,Z2402,Z3762⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5666 u50 50) u100 100) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1495 u125 125),(R Z7305 u52 52),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2663,(R Z4228 u22 22)⟩,⟨⟨(R u76 Z598 76),(R Z5990 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7712 u24 24),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u127 Z3242 127),(R Z4596 u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z6831 u24 24),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u40 (R Z2052 u38 38) 40),Z3515,(R (R (R Z5043 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z7059,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2477 u46 46) u64 64),Z3859⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1564,(R Z7446 u28 28),Z1564,Z1564⟩,(R u57 Z2946 57),(R Z4296 u90 90)⟩,⟨⟨Z651,Z6713,Z651,Z651⟩,⟨(R Z1817 u107 107),(R (R (R Z7768 u28 28) u52 52) u55 55),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z3303 126),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R u76 Z803 76),(R Z6861 u52 52),(R u76 Z803 76),(R u76 Z803 76)⟩,Z2191,Z3610,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20558 ok20558)
