import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 1008894837821505688) (lf 8486421091800106762264) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127007486189767) (lf 8634085144969901506636) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 101165807435796) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 101166210834470) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742821) (lf 7453205266386399789082) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013756563) (lf 918828887084204043) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 864785690750517292) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 6493947543058389352456) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 855785095679164458) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 1035953267949748324) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 1053944574500094006) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 6493947545257412608012) (lf 15101321435) (lf 15101321435)) (lf 3326235))) (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 3557138467) (lf 981870486713860124) (lf 3557138467) (lf 3557138467)) (node (lf 57729259986953) (lf 9150639022727563657306) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 1071950177184858132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 83572212269080) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 123151745187880) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 134705745166440) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503516619794991923246) (lf 8781442897289941483546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84022336846697872777953286) (lf 125353654517812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161600663) (lf 6494019600652427411464) (lf 14161600663) (lf 14161600663)) (node (lf 2105537) (lf 7674728336952530599984) (lf 2105537) (lf 2105537))) (node (node (lf 103364630364300) (lf 702645108377616408) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695649) (lf 1035953265466703926) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338129) (lf 6272640659568023879692) (lf 6510338129) (lf 6510338129)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3293535) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 918820090991247388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595147913) (lf 1103469878763061256) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 6272586621870053474326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385055) (lf 864776894657298443) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1008911876090232872) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 7453250305681208459296) (lf 1007667) (lf 1007667))) (node (node (lf 2214797333) (lf 981886979388424203) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 128654404042796) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1044949475108126800) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1053925882802274328) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8634103149472806371386) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 7453340366678639755276) (lf 6913040483) (lf 6913040483)) (lf 3391797))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (node (lf 7046766601) (lf 8265042150715703230492) (lf 7046766601) (lf 7046766601)) (node (lf 99740291233317385855918090) (lf 16443179028) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 7231916392896497319958) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 109960223064104) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 1008926169741606952) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 909801896485748744) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 882806693175001126) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 981896874993221643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 1026930672914726964) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321755) (lf 855760899175251980) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 87045020344130017658339344) (lf 1026904284635512856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 8412634141893413404744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8634112179769926238370) (lf 1044917583901540372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211583)))) (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 125358016593996) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780423) (lf 909815090625380372) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 3375485) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 837764092583575592) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 936839990213214246) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 828753601236353050) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004465171) (lf 11543085067) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 11543150636) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 8781343808202534502408) (lf 1794259) (lf 1794259)) (node (lf 140753864851644) (lf 7453367404769078444074) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 18143888187405) (lf 15301959780) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 1008916274136809526) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843423) (lf 7305604284502109274124) (lf 1843423) (lf 1843423)) (lf 3490077))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 3557105669) (lf 1053928081825529884) (lf 3557105669) (lf 3557105669)) (node (lf 7047028805) (lf 9150612004428334268512) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 111063023042580) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918820095354028164) (lf 1053925885017407512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1062952877965025450) (lf 112155286749224) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 936861435992506508) (lf 936853184352747582) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943847) (lf 7453340374375221149722) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632915856606773254) (lf 1138740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644513944) (lf 9150503889449974857772) (lf 16644513944) (lf 16644513944)) (node (lf 14094483606) (lf 828759097586614280) (lf 14094483606) (lf 14094483606)) (node (lf 3162371) (lf 8781560002974881234992) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 8264843990133075312664) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595480224) (lf 15704342582) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510223393) (lf 7674593209172499939340) (lf 6510223393) (lf 6510223393)) (lf 3162411))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 1035913683047710748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 101164197568520) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 828750302432985110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302667) (lf 981870490002604060) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 12885426216) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 6493884492663606050824) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7453340377673756033056) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 12483387450) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295844155546) (lf 123151745204276) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961290) (lf 7674755336560062316552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 7453376422963449479230) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 8264916047727113371672) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 8191264172823892541452) (lf 6913024035) (lf 6913024035)) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 792716006044074006) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900334283) (lf 8781442895090918227990) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 5435957257) (lf 123151745089547) (lf 5435957257) (lf 5435957257)) (node (lf 35737416572945) (lf 1026943867054456872) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 5903633718300100444168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140754200461544) (lf 999900283486847014) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 102815008792731) (lf 1008926172627337306) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 13690830900) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794717) (lf 936825693675880460) (lf 794717) (lf 794717)) (lf 3162391)) (node (node (lf 87046201075363972919787536) (lf 8264979098121896673304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 8412724213885960978504) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 765696601867108372) (lf 7315693637) (lf 7315693637)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 126454038577176) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 8412724223781565628506) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118569510) (lf 101166210138132) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 42334217674757) (lf 3473789) (lf 42334217674757) (lf 42334217674757)) (node (lf 3020251149) (lf 1035922479140667432) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947084) (lf 1103509463463952426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 6494019610548032061466) (lf 15906726061) (lf 15906726061))) (node (node (lf 3556974613) (lf 102263909990452) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680295) (lf 1026915279751790636) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 7453205256490795139080) (lf 14698569875) (lf 14698569875)) (node (lf 16040845503) (lf 8560199070791429079082) (lf 16040845503) (lf 16040845503))) (node (node (lf 10478164982626875768844) (lf 15704342539) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691323553) (lf 13690830902) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 6125039685380314759180) (lf 14967070927) (lf 14967070927)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 10773132750418941853700) (lf 774704901438930972) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 5436416009) (lf 9150639026026098540640) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 909835981346619412) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 774704900767711243) (lf 139275) (lf 139275)) (node (lf 1062952877965025420) (lf 442408) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 1103512763743715396) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7674755346455666966554) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 119852807667723) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 8486511174787770613804) (lf 34638576115739) (lf 34638576115739)) (node (lf 991329) (lf 8560081958509419560968) (lf 991329) (lf 991329)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 85772107743256) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8043699252721969889338) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 8781415867995595816972) (lf 141302345490593) (lf 141302345490593)) (lf 3309867))) (node (node (node (lf 107761535877253) (lf 3359079) (lf 107761535877253) (lf 107761535877253)) (node (lf 3288670247) (lf 1026906483658768412) (lf 3288670247) (lf 3288670247)) (node (lf 1044949476249747592) (lf 76974068498444) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080077512) (lf 7453232285785140805654) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433735) (lf 10470121500) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1035937872303685672) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 675614712372822024) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7453250308979743342630) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278472) (lf 12885426187) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 918836583665713204) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 8781587002582412951560) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7674737355146901635140) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 981868287690702872) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8412724209487914467392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 747680004065902612) (lf 15772459235) (lf 15772459235)) (lf 3473719))) (node (node (node (lf 83572078723204) (lf 3391859) (lf 83572078723204) (lf 83572078723204)) (node (lf 102816082665643) (lf 119857237147676) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 1103492969715548186) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 7453376400973216923670) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 128652189450280) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681310224) (lf 1117015860944044072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085573325) (lf 828744803935240200) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 7305793449980110340134) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 14630871130) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 1026943867054456884) (lf 12953575611) (lf 12953575611)) (node (lf 761885) (lf 5682272791614206427148) (lf 761885) (lf 761885)) (lf 3293463)) (node (node (lf 106113677910169) (lf 7527172385566955733016) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630151012419) (lf 125357748158536) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229124) (lf 882790193923571732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 85765396955164) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 8634103167064992415834) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777095) (lf 909818389160312852) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 9060024331) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 3624304680) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 134703329247300) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 8191120065332397817882) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83417800140907063963435012) (lf 119852807651339) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65425170161687) (lf 105564659515436) (lf 65425170161687) (lf 65425170161687)) (node (lf 565269) (lf 7305658325498614562824) (lf 565269) (lf 565269)) (node (lf 140753462083774) (lf 1044936280431722544) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 103914654638221) (lf 16643981323) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 1026943867054456886) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 7231844329804901122060) (lf 14967070879) (lf 14967070879)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595147973) (lf 136354743648356) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 1071967769371164692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385035) (lf 85765531074571) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1008908577555300392) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1103509466014089296) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 8781587012478017601562) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 442379) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104751532957909018) (lf 8634103141776224976940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 991257) (lf 7453340364479616499720) (lf 991257) (lf 991257)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 837753097467265048) (lf 6375858207) (lf 6375858207)) (node (lf 97322144410151951708749891) (lf 119859250413626) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140752589668512) (lf 855785093665898508) (lf 140752589668512) (lf 140752589668512)) (lf 3244337))) (node (node (node (lf 581639) (lf 3342697) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 102265050841116) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979623499) (lf 1103509461450686476) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 7231889371298733047830) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 9328574504) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1008918473160097832) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 765686706262409224) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 7674638259462424887334) (lf 2007269) (lf 2007269))) (node (node (lf 101165808427144) (lf 1008916274136809483) (lf 101165808427144) (lf 101165808427144)) (node (lf 12684992669) (lf 918839882200645684) (lf 12684992669) (lf 12684992669)) (node (lf 122060489244826) (lf 747674506507747340) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 8781560015069509140550) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 864774695634255896) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571875973) (lf 125357211287616) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 855766396733407252) (lf 15504007363) (lf 15504007363)) (lf 3440955))) (node (node (node (lf 109961364447366) (lf 3252619) (lf 109961364447366) (lf 109961364447366)) (node (lf 129205167038635) (lf 9150593952646429409308) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1103503965234642976) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1071986469458493610) (lf 828750302701420570) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570256915) (lf 1138728) (lf 5570256915) (lf 5570256915)) (node (lf 11879694508) (lf 15704342568) (lf 11879694508) (lf 11879694508)) (node (lf 114912791199944) (lf 8781325793804024987656) (lf 114912791199944) (lf 114912791199944)) (node (lf 893021) (lf 8191264187117543702566) (lf 893021) (lf 893021))) (node (node (lf 8043492070650799079562) (lf 15033491552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1117018059967332404) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756454942) (lf 7453160222693544607756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195163)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106405347334) (lf 136352864600136) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099008067021611204) (lf 1071941381091704852) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457347))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 9150503878454858579992) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503794375) (lf 123158993305676) (lf 15503794375) (lf 15503794375)) (node (lf 65427989127239) (lf 855771894291628052) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 128653330300956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 1103489671985922086) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 7674566195271317061658) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161240211) (lf 918828891312324652) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 918828887084269612) (lf 3691421747) (lf 3691421747)) (node (lf 745555) (lf 7231817306008113594376) (lf 745555) (lf 745555)) (node (lf 2007277) (lf 909828291207708714) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 1053967666459263076) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 12482723894) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 828747003226963980) (lf 123710025195727) (lf 123710025195727)) (lf 3375389))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 6778429475) (lf 1008892084880736284) (lf 6778429475) (lf 6778429475)) (node (lf 5436416069) (lf 136354072559706) (lf 5436416069) (lf 5436416069)) (node (lf 127008828350631) (lf 909823886718533652) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 83572212285464) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 426024) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 127555697860712) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648378493627121710) (lf 855785094605422618) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10256524826167014998022) (lf 126452897726516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 8412634126500250615852) (lf 136902151184537) (lf 136902151184537)) (node (lf 14966907031) (lf 7453250292487068925960) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 7453376415266868084784) (lf 17249018081) (lf 17249018081))) (node (node (lf 103364831715468) (lf 7084252369413516525592) (lf 103364831715468) (lf 103364831715468)) (node (lf 141300197630113) (lf 15301640246) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338081) (lf 6494001588452941152268) (lf 6510338081) (lf 6510338081)) (lf 3260711))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 88859811120685952352403462) (lf 981870486713958428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 1103473177297993736) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 6493947550754970746902) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 864776899690758172) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1026926274868150312) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7453277327278972731424) (lf 811091) (lf 811091))) (node (node (lf 1677893641) (lf 1026922976333217803) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 9150638997438796218412) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398212635) (lf 7453376393276635529224) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 1044957171689521246) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 10200875032) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 125356808634426) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 7453367388276404027404) (lf 7181475939) (lf 7181475939)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 8412616103305648078876) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 134703328296980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 7453277321781414592534) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957261) (lf 109960491499560) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 1035947767908483112) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 936823494652624904) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147497) (lf 891813892429758502) (lf 8121147497) (lf 8121147497))) (node (node (lf 85232590831888008332066826) (lf 981896878281670732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 13422362676) (lf 34638576148511) (lf 34638576148511)) (node (lf 761947) (lf 882782497342128140) (lf 761947) (lf 761947)) (lf 3326223)) (node (node (lf 87046200935750735069642768) (lf 1053925882802389016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 112163608428616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1071939182068416532) (lf 1876069) (lf 1876069)) (lf 3244351)))) (node (node (node (node (lf 548871) (lf 3195211) (lf 548871) (lf 548871)) (node (lf 319523) (lf 9150593950447406153752) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 128656551526476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 936836688792256532) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 3288703019) (lf 900814488306286632) (lf 3288703019) (lf 3288703019)) (node (lf 59928820162573) (lf 1103509463195516966) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 7231871359099246788634) (lf 7315497005) (lf 7315497005))) (node (node (lf 3556941843) (lf 11543863340) (lf 3556941843) (lf 3556941843)) (node (lf 12550824083) (lf 1116987273641361452) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 6125039683181291503624) (lf 1728707) (lf 1728707)) (node (lf 17248936159) (lf 7453376411968333201450) (lf 17248936159) (lf 17248936159))) (node (node (lf 10478164982626875818004) (lf 1053968765970890854) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691421857) (lf 13422362678) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 6778429481) (lf 10469310492) (lf 6778429481) (lf 6778429481)) (node (lf 4899512329) (lf 126458870415456) (lf 4899512329) (lf 4899512329)) (node (lf 1044962122311188646) (lf 909831583300042772) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 918828891447050372) (lf 10201653272) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907596) (lf 123151745204264) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697804) (lf 1103509464806129726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411994831) (lf 7453367395972985421850) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10268893331) (lf 136348770959412) (lf 10268893331) (lf 10268893331)) (node (lf 136352328261784) (lf 8265123224305089069100) (lf 136352328261784) (lf 136352328261784)) (node (lf 14899789974) (lf 7231916385199915925512) (lf 14899789974) (lf 14899789974)) (node (lf 3187075) (lf 8781587024572645507120) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 8412417942723020161048) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 16643981366) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944728738600452128) (lf 828755799320117260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 10469408796) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044949476249747652) (lf 1103489669972656136) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093924) (lf 7453205264187376533526) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1116998268757737512) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 7453115184498247565320) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7453376406470775062560) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349911) (lf 981890281211904064) (lf 101715631349911) (lf 101715631349911)) (node (lf 846779546229620890) (lf 125351036895284) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 8191264170624869285896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 7674755366246876266558) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 8412490000317058220056) (lf 14966579351) (lf 14966579351)) (node (lf 5167947843) (lf 109964048269376) (lf 5167947843) (lf 5167947843)) (node (lf 7181459523) (lf 8781559983183671934988) (lf 7181459523) (lf 7181459523)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 936831194120192022) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 909828289865531414) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 125351036780555) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1035951066443415592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502292496) (lf 6124994647185017716744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140754200461496) (lf 1044936279760633894) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120407194837147) (lf 1026940568519524363) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 1008926169741606964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 999876089398591500) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 87046201075363972785569808) (lf 8486340027006813945880) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 43435608825923) (lf 8634085142770878251080) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134568226422340206660) (lf 792718200033984532) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 8634085152666482901082) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 855775192826560532) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234859) (lf 1053936877918584872) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939107644646129676) (lf 101166881923120) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 7231889373497756303386) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465157) (lf 105557411659787) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307680279) (lf 11543167020) (lf 34638307680279) (lf 34638307680279)) (node (lf 679957) (lf 6494001586253917896712) (lf 679957) (lf 679957)) (node (lf 17181819102) (lf 8781559999676346351658) (lf 17181819102) (lf 17181819102))) (node (node (lf 88521223397517) (lf 15704612970) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 1026940568519524406) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827035) (lf 6272613637970259607564) (lf 1827035) (lf 1827035)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 10773348923201055637508) (lf 7084324429206577840156) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 57729796874249) (lf 136354475212896) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 936859778536783892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 774704907143184412) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 136347495350312) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1103509465343000646) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 8191264180520473935898) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619768341) (lf 119856096297014) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 8634085127377715462188) (lf 34638576050203) (lf 34638576050203)) (node (lf 794649) (lf 8781442887394336833544) (lf 794649) (lf 794649)) (node (lf 3260675) (lf 909835988728627270) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 9150287705672744402968) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 8265060181606887161914) (lf 5570601027) (lf 5570601027)) (node (lf 141302345375905) (lf 7231916387398939181068) (lf 141302345375905) (lf 141302345375905)) (lf 3326251))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 10469425180) (lf 2751782921) (lf 2751782921)) (node (lf 1044949476249731208) (lf 1103466580496564236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 7674593214670058078230) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 1116978478823964700) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1053952271081603112) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 693629111150739464) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 828759099599880230) (lf 1728691) (lf 1728691))) (node (node (lf 87971199107208) (lf 12886040640) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685107357) (lf 1008908577555300404) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 675616911396077580) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749213) (lf 1008889885857579032) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 123158187999296) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 765694402843820052) (lf 15369789635) (lf 15369789635)) (lf 3522871))) (node (node (node (lf 900803497552822404) (lf 3424627) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204361732267) (lf 9150566931048665137180) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 134702523744288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 7674755344256643710998) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 327687) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132547092496) (lf 15301640232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573321) (lf 7231799291609604079624) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 7453367402570055188518) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 1117012563684425818) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 15033172020) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 6124994649384040972300) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 123705863954585) (lf 8265042148516679974936) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027628456416746422278) (lf 9150611991234194735176) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099008067021611234) (lf 891797393312530452) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 837755296490520604) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 125358956118106) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 936839987327189012) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017453136398098442) (lf 702645114081869848) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7315234829) (lf 102258474123304) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 134703463465030) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8781415875692177211418) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 119856096297012) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 8265042159511796252716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531274456344330260) (lf 7453232278088559411208) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 15973728446) (lf 7453340386469849055280) (lf 15973728446) (lf 15973728446))) (node (node (lf 87971467575436) (lf 16644137080) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115557105825) (lf 1035951066443415606) (lf 106115557105825) (lf 106115557105825)) (node (lf 1827023) (lf 7305631306099873546252) (lf 1827023) (lf 1827023)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 94568469331996) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 136354877866086) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738601) (lf 1071984262045827092) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647179) (lf 85771235541020) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1026922976333217832) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1103512766159634536) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 6494001599448057430048) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1138742) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 125355869110316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120967241) (lf 7305793433487435923464) (lf 8120967241) (lf 8120967241)) (node (lf 3514795) (lf 999910180299456586) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 864774695634141208) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 9150566947541339553850) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 882806691430170636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260721))) (node (node (node (lf 1122439) (lf 3359083) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 8265006121918684200988) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 82471626653716) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801067) (lf 7453250300183650320406) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 927837191354269830) (lf 102263909990440) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 16040583343) (lf 1026932871938015272) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 792708304429285384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1053952273296474184) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 765688905285664780) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 8560226107782356140102) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777233) (lf 918817891968008216) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 136352327729216) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 882787994900283412) (lf 15504007331) (lf 15504007331)) (lf 3506491))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 8486529180390187106332) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 1103509462792863776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 7010483408616565243930) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 136348770959400) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 1117021358502264872) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329751244) (lf 5903651732698609958920) (lf 123159329751244) (lf 123159329751244)) (node (lf 208915397443676) (lf 8781559997477323096102) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 8043618172539944263818) (lf 15033171979) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 15435874356) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393756454942) (lf 5903651734897633214476) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244315)) (node (node (lf 123708011454621) (lf 9150485864056349065240) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 8265123241897275113548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 747685501624123412) (lf 1892455) (lf 1892455)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1008911880453079192) (lf 8486484142194890063896) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165251) (lf 9150593979034708475980) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 882793492458504212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 8633913991695816810634) (lf 136349911810076) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 1103492970520854566) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 6272640667264605274138) (lf 7315742765) (lf 7315742765))) (node (node (lf 945853788618670227) (lf 981879282806915083) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3959857203) (lf 981879282806980652) (lf 3959857203) (lf 3959857203)) (node (lf 680003) (lf 7453178234893030866952) (lf 680003) (lf 680003)) (node (lf 2007229) (lf 1044936280029069354) (lf 2007229) (lf 2007229))) (node (node (lf 51129505521691) (lf 15301927012) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926222913568) (lf 1116994970222805046) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435)) (lf 3391773))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 3557138473) (lf 1026906483658653724) (lf 3557138473) (lf 3557138473)) (node (lf 57729796874309) (lf 8486529217773582450784) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 936845484885409812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 837753102903230488) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 136347495333928) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1103492972131467326) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493358686254) (lf 909828290133966874) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10256632912558071889926) (lf 1105972) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12886417560) (lf 8633995055385167888428) (lf 12886417560) (lf 12886417560)) (node (lf 14899888326) (lf 7674611221371986198536) (lf 14899888326) (lf 14899888326)) (node (lf 17249018049) (lf 7674755358550294872112) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 15435874358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332689952801) (lf 828753600296828940) (lf 53332689952801) (lf 53332689952801)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 1008892084880834588) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455598217) (lf 1103478674856214536) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659657) (lf 7453178242589612261398) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647215) (lf 918820095219302428) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1035933474257109032) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 6124949611188743929864) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 909828290536620064) (lf 679987) (lf 679987))) (node (node (lf 2214797321) (lf 1053944576715079738) (lf 2214797321) (lf 2214797321)) (node (lf 855787295844221098) (lf 136350985551916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 7674737322161552801800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 1071984267011932264) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 774702702281457688) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7453376395475658784780) (lf 7181492323) (lf 7181492323)) (lf 3473717))) (node (node (node (lf 22541666230281) (lf 3260783) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 134703730999316) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245323) (lf 7674638250666331865110) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 2214731785) (lf 112159514787880) (lf 2214731785) (lf 2214731785)) (node (lf 26941055115281) (lf 1053962166686400552) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 1071931485487005704) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 909828290939273254) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 1053954472319729740) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 1117002666804314164) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869901) (lf 891789696731086860) (lf 6241869901) (lf 6241869901)) (lf 3195157)) (node (node (lf 87046201075363972919820312) (lf 10200989720) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1026932878448541828) (lf 8265123239698251857992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258211) (lf 720660604922314772) (lf 7047258211) (lf 7047258211)) (lf 3277119)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 352291) (lf 8486529178191163850776) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9150639015030982262860) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 765703198936973332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1008900880973791272) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 1103492970789290026) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726117) (lf 7453232287984164061210) (lf 15906726117) (lf 15906726117))) (node (node (lf 29139004497941) (lf 1116987274916986924) (lf 29139004497941) (lf 29139004497941)) (node (lf 102266595197074) (lf 981879282806997036) (lf 102266595197074) (lf 102266595197074)) (node (lf 1728659) (lf 6493974564656153624584) (lf 1728659) (lf 1728659)) (node (lf 17248936127) (lf 7674755355251759988778) (lf 17248936127) (lf 17248936127))) (node (node (lf 10478164982626875817996) (lf 15435874315) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389105) (lf 1117002666804314166) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 7674539165976971395084) (lf 15101321423) (lf 15101321423)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 3557138437) (lf 1116978477548240924) (lf 3557138437) (lf 3557138437)) (node (lf 57729259970569) (lf 9150621011627589025888) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166769830) (lf 909834881834975252) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 918828892453707914) (lf 85764591550475) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8707709976289488486540) (lf 125351036895272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 1103490773510832196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 8781532969282489057306) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671562903) (lf 102263909990454) (lf 10671562903) (lf 10671562903)) (node (lf 136352328261784) (lf 119858310889516) (lf 136352328261784) (lf 136352328261784)) (node (lf 122059885166742) (lf 7305703361494888349704) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195139) (lf 909831590682116158) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 8486204919017992585240) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 105565599039546) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 7010528436916257636364) (lf 141302345490641) (lf 141302345490641)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504774) (lf 1116978477548339228) (lf 126455515504774) (lf 126455515504774)) (node (lf 936859236700815496) (lf 1103509461182251016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 6494001593950499291158) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 1053928084040663068) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1008916274136809512) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 7674476113383164837896) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7674755349754201849888) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462601) (lf 1008911878976176192) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 126450682740788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584816600607743361050) (lf 8781559980984648679432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 8191264200311683235902) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 94568200896536) (lf 14966841503) (lf 14966841503)) (node (lf 6778593349) (lf 8265060184905422045248) (lf 6778593349) (lf 6778593349)) (node (lf 7181459491) (lf 693636807732150292) (lf 7181459491) (lf 7181459491)) (lf 3408183))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509461699) (lf 1103509462121775126) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 936849887629803542) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 125353654517800) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1053965465221333032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 6272568599774962565128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905574121656) (lf 1071957877524906022) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 102814874558611) (lf 1053962168901124186) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1026940568519524404) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321693) (lf 1044912086343385100) (lf 6510321693) (lf 6510321693)) (lf 3227927)) (node (node (lf 88521357631641) (lf 102264782405656) (lf 88521357631641) (lf 88521357631641)) (node (lf 56629748359235) (lf 123158724870216) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132963) (lf 101165404733460) (lf 130307766132963) (lf 130307766132963)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 882796790993436692) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 11543085096) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082885) (lf 1103492971191943216) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909))) (node (node (lf 3557007381) (lf 112155286732811) (lf 3557007381) (lf 3557007381)) (node (lf 34638307581975) (lf 1116987273641377836) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241804357) (lf 828753600028393480) (lf 6241804357) (lf 6241804357)) (node (lf 17181819070) (lf 909828291610361904) (lf 17181819070) (lf 17181819070))) (node (node (lf 103914654638235) (lf 1117021359777448042) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744801) (lf 1053962166686400566) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070879) (lf 828750301761896460) (lf 14967070879) (lf 14967070879)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 126459138850916) (lf 7047028745) (lf 7047028745)) (node (lf 57731273498665) (lf 999910174259494932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 85765396856843) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 864793387331960872) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1103509465611436106) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 8560199061995336056858) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13745439023113) (lf 123154631229494) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 123156845821996) (lf 32439015923739) (lf 32439015923739)) (node (lf 991305) (lf 909828288926007304) (lf 991305) (lf 991305)) (node (lf 3318163) (lf 1044943977549987910) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 774702701744554008) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668560) (lf 7453277316283856453644) (lf 140752589668560) (lf 140752589668560)) (lf 3178801))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1116978477548355612) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 747674512212148236) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 8781397859094644441110) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 3489988619) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 13422362664) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 720650709317615624) (lf 14966972615) (lf 14966972615)) (node (lf 134155586912434) (lf 7305703377987562766374) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 101165808427158) (lf 1116998270033264704) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953559213) (lf 1053944574500094004) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 693631310173995020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8560199085085080240196) (lf 3293453) (lf 3293453))) (node (node (lf 18143888220177) (lf 1026904284635496472) (lf 18143888220177) (lf 18143888220177)) (node (lf 125907840311491) (lf 9150593972437638709312) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 792716001010696212) (lf 15369789603) (lf 15369789603)) (lf 3359035))) (node (node (node (lf 109960357789828) (lf 3473779) (lf 109960357789828) (lf 109960357789828)) (node (lf 102815948431523) (lf 8412724189696705167388) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 1103489671583268896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458690250) (lf 6125039693076896153626) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812111379) (lf 1105960) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 7453160220494521352200) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007675) (lf 7453376409769309945894) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 1026943869671735392) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 1117015860944044084) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 6272568601973985820684) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 123708011454623) (lf 8412616101106624823320) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 126457259802696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867797004484) (lf 909811792090447892) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 1017911383730471075) (lf 864776894657396764) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 7047028807) (lf 126458467762266) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 101166478606356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136196747268) (lf 83571943735320) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 112155286732840) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 134704134553680) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 7231916395095520575514) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 30238650343447) (lf 123154631229492) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 109962706092076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005383) (lf 7674593206973476683784) (lf 14967005383) (lf 14967005383)) (node (lf 2105593) (lf 7305793455477668479024) (lf 2105593) (lf 2105593))) (node (node (lf 103364831715482) (lf 702645107438092312) (lf 103364831715482) (lf 103364831715482)) (node (lf 106115288670369) (lf 15033172022) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826975) (lf 7453205258689818394636) (lf 1826975) (lf 1826975)) (lf 3162407))) (node (node (node (lf 73733) (lf 3211615) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 9150359765465805717532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 136355146301546) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731139051561) (lf 5903651740395191353366) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385031) (lf 837755296490422283) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 1053944574500093992) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 630578715964833800) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 828753601639006240) (lf 1007715) (lf 1007715))) (node (node (lf 1677910025) (lf 136348770959414) (lf 1677910025) (lf 1677910025)) (node (lf 105016045559987) (lf 9150611975841031946284) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510157849) (lf 7453367386077380771848) (lf 6510157849) (lf 6510157849)) (node (lf 3547567) (lf 1044946176573243466) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1008889885857480728) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 123157785346106) (lf 13624713411) (lf 13624713411)) (node (lf 140752589553824) (lf 909828289194442764) (lf 140752589553824) (lf 140752589553824)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 3288670217) (lf 8412580074508629049372) (lf 3288670217) (lf 3288670217)) (node (lf 99739700883462732043010058) (lf 134700509380628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 7674611229068567592982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 105557411561483) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 13690830888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 855758700151996424) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8781442903887011250214) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 13422878792) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 12885426228) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 792710503452540940) (lf 120410617757850) (lf 120410617757850)) (lf 3244303)) (node (node (lf 53330676293661) (lf 981868287690719256) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878649893058) (lf 8043699260418551283784) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772442819) (lf 909809593067159572) (lf 15772442819) (lf 15772442819)) (lf 3522875))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 129205167055019) (lf 125354795368476) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 1071985919098699946) (lf 7231844337501482516506) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 94561490010123) (lf 12013723795) (lf 12013723795)) (node (lf 12886352046) (lf 16643981352) (lf 12886352046) (lf 12886352046)) (node (lf 123159329751240) (lf 6125012661583527231496) (lf 123159329751240) (lf 123159329751240)) (node (lf 2105589) (lf 7453277332776530870314) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 15033524320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 15704342580) (lf 1581121) (lf 1581121)) (node (lf 1576312652513787934) (lf 6125012663782550487052) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3277083)) (node (node (lf 123708011454617) (lf 8265060162915189489688) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490512067) (lf 8412724216084984234060) (lf 13490512067) (lf 13490512067)) (node (lf 57731273482311) (lf 765699900402040852) (lf 57731273482311) (lf 57731273482311)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 1008911880453062808) (lf 8412724187497681911832) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15503777987) (lf 8634103159368411021388) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365607) (lf 891800691847462932) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 94561624227880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 909818392448942118) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6494001596149522546714) (lf 7315693645) (lf 7315693645))) (node (node (lf 15944596496403) (lf 1026915279751708683) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959873587) (lf 1008900880973856812) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 7674539163777948139528) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 7453340383171314171946) (lf 1941693) (lf 1941693))) (node (node (lf 15944730714125) (lf 15301640203) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 1116998268757737526) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 7231817308207136849932) (lf 15101321423) (lf 15101321423)) (lf 3440925))) (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 6778363945) (lf 1035913683047612444) (lf 6778363945) (lf 6778363945)) (node (lf 44535120437257) (lf 125359358771296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999238) (lf 104465953177620) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 774704907278172292) (lf 981868290979348504) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580123788) (lf 102258474139688) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1062963875027697860) (lf 909831586588475454) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503516619794991923246) (lf 936849887898239002) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856673923078) (lf 425995) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16644571321) (lf 112161729380396) (lf 16644571321) (lf 16644571321)) (node (lf 14899888278) (lf 8781415865796572561416) (lf 14899888278) (lf 14899888278)) (node (lf 17248821441) (lf 8191264192615101841456) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 8043483061248158040088) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545760) (lf 1117019159478976566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510321745) (lf 7453232280287582666764) (lf 6510321745) (lf 6510321745)) (lf 3326247))) (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (node (lf 95668720124038) (lf 1026906483658752028) (lf 95668720124038) (lf 95668720124038)) (node (lf 128106595131529) (lf 134702523547656) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 8781343815899115896854) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 981870486713761803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1053947873035026472) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 6272523563778688778248) (lf 14027448523) (lf 14027448523)) (node (lf 13651140118577370775602) (lf 1044936279357980704) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10330320810210796666888) (lf 12482723851) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 855787295844221082) (lf 112155286749236) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 8560181037701221892104) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 7453367415764194721854) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 7379472332187444281368) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 128655343566906) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 7674755338759085572108) (lf 6913024067) (lf 6913024067)) (lf 3506485))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 8265060165114212745244) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 134705744510996) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 8560081966206000955414) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 3288473609) (lf 119856096297000) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 14630469672) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553310987325458780586000) (lf 5682272789415183171592) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185273) (lf 936849888703545382) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897410068490) (lf 13691347020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 1008918473160097844) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241869853) (lf 909804095509004300) (lf 6241869853) (lf 6241869853)) (lf 3227925)) (node (node (lf 87046201075363972919820304) (lf 7527109335172172431384) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026932878649892996) (lf 8486484168583169130568) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258181) (lf 747682203089190932) (lf 7047258181) (lf 7047258181)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3293515) (lf 286731) (lf 286731)) (node (lf 417827) (lf 125354526933016) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 136353133035596) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 792724797103849492) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 1026915279751708712) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 909820591472197674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 8781397861293667696666) (lf 15906726093) (lf 15906726093))) (node (node (lf 1946361877) (lf 9328574516) (lf 1946361877) (lf 1946361877)) (node (lf 169328347856916) (lf 1008900880973873196) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (node (lf 17248805055) (lf 8191264189316566958122) (lf 17248805055) (lf 17248805055))) (node (node (lf 10478164980977407000588) (lf 15436177510) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 1008918473160097846) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 8781343810401557757964) (lf 15101321375) (lf 15101321375)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 6778429485) (lf 774704901304713244) (lf 6778429485) (lf 6778429485)) (node (lf 7047094345) (lf 128657893703776) (lf 7047094345) (lf 7047094345)) (node (lf 1071983720075411622) (lf 936856480001851412) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980775231620) (lf 85771235426332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674252) (lf 126450682740776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062963875027648652) (lf 1103509465208782916) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040943791) (lf 7453376403172240179226) (lf 16040943791) (lf 16040943791))) (node (node (lf 711652314142883974) (lf 105562444922934) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 794697) (lf 7453277314084833198088) (lf 794697) (lf 794697)) (node (lf 3227907) (lf 936853188446388286) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 8633778871607937433624) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 109963645616186) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 7453250294686092181516) (lf 123710025113761) (lf 123710025113761)) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 918820090991263772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560226109437932765320) (lf 134699569807372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093896) (lf 828753600967917590) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 10469212171) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1026930672914726952) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 8781280757807751200776) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 828755801064947750) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 1035933476740448320) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 442420) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 8560226073697495678984) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8781560010671462629438) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 9150359763266782461976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778626117) (lf 119859653066816) (lf 6778626117) (lf 6778626117)) (node (lf 15504023779) (lf 720658405899026452) (lf 15504023779) (lf 15504023779)) (lf 3424567))) (node (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 1103469879971020826) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 7453340372176197894166) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 126453166161960) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 15033172008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 6493929528659879837704) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180968632) (lf 7453340380972290916390) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120407060603027) (lf 14630469643) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 14630469684) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 1071933684510261260) (lf 761933) (lf 761933)) (lf 3277079)) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 855768595756695572) (lf 130307766132933) (lf 130307766132933)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3490125) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 774704900767809564) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 9150593986731289870426) (lf 5436416071) (lf 5436416071)) (node (lf 128108608643239) (lf 891803990382395412) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7315267629) (lf 1116987273641295912) (lf 7315267629) (lf 7315267629)) (node (lf 130306155323595) (lf 1103509463866605616) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906480301) (lf 7674611231267590848538) (lf 15906480301) (lf 15906480301))) (node (node (lf 3556941829) (lf 112159514787892) (lf 3556941829) (lf 3556941829)) (node (lf 65425170161703) (lf 8265006130714777223212) (lf 65425170161703) (lf 65425170161703)) (node (lf 761877) (lf 7231871349203642138632) (lf 761877) (lf 761877)) (node (lf 17181687998) (lf 936849889374634032) (lf 17181687998) (lf 17181687998))) (node (node (lf 103914386186381) (lf 16644104312) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 14630469686) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 7010483400919983849484) (lf 14967070927) (lf 14967070927)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 8264916049926136627228) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912455614661) (lf 128658162139236) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500754985) (lf 1044946171204288532) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 85771235524636) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 981886979388424232) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1103503968455868496) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 8781559990880253329434) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 1105974) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 9150593961442522431532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 598041) (lf 1044936277747367944) (lf 598041) (lf 598041)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 83566373699608) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 8634058113476532584506) (lf 6644359235) (lf 6644359235)) (node (lf 123709957996704) (lf 7674638245168773726220) (lf 123709957996704) (lf 123709957996704)) (lf 3211569))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 8412553052910864777244) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081294923) (lf 101164466003980) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930565173291) (lf 6494019608349008805910) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695903) (lf 9328558120) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 981896874993221672) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 747672307484491784) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 7453277330577507614758) (lf 2040053) (lf 2040053))) (node (node (lf 101165338640520) (lf 1008916274136809479) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559197) (lf 12482723892) (lf 12953559197) (lf 12953559197)) (node (lf 122060489244874) (lf 720652908340871180) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326221) (lf 8560226106682844512324) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 10200973336) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 8486529200181396406336) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 101165136265236) (lf 15772475619) (lf 15772475619)) (lf 3391803))) (node (node (node (lf 900803497552822404) (lf 3539315) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 1103496268653133856) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690218) (lf 6272613645666841002010) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 327691) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 15435874344) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 7674521149379438624776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007725) (lf 7674755353052736733222) (lf 1007725) (lf 1007725))) (node (node (lf 6862900449933387776138) (lf 1053965467436007520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 15301640244) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 6493929530858903093260) (lf 53332690034767) (lf 53332690034767)) (lf 3162395)) (node (node (lf 106113677893785) (lf 8633977029991542095896) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027736542807803314182) (lf 128656283091016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008066820260036) (lf 936833390257324052) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424579)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 3557105699) (lf 918820090991149084) (lf 3557105699) (lf 3557105699)) (node (lf 4899528713) (lf 128657491050586) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526599) (lf 909820588183601172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 774702708119928856) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577771) (lf 119852807651368) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 114361558327376) (lf 130306155323589) (lf 130306155323589)) (node (lf 1648378493627318318) (lf 7453277323980437848090) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 30238650327059) (lf 125351036878859) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437512784544503578646) (lf 9150485875051465343020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005335) (lf 8560036922513145774088) (lf 14967005335) (lf 14967005335)) (node (lf 2105569) (lf 7453367408067613327408) (lf 2105569) (lf 2105569))) (node (node (lf 846764701413228684) (lf 6346382606463792283672) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695665) (lf 1117015860944044086) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 7674566187574735667212) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 864776894657495068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 134705744666728) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 6125012669280108625942) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647175) (lf 837755301926486044) (lf 647175) (lf 647175)) (node (lf 4228243499) (lf 12482723880) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 7453232291282698944544) (lf 1007699) (lf 1007699))) (node (node (lf 18143619751945) (lf 918836583665713163) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956157976) (lf 7674728314962298044424) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 3383707) (lf 999913478834339920) (lf 3383707) (lf 3383707))) (node (node (lf 12819112095) (lf 1026904284635398168) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1044936278015803404) (lf 1859683) (lf 1859683)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 105563585773596) (lf 7046832169) (lf 7046832169)) (node (lf 99740291179273090748661770) (lf 134701985955860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 8781415873493153955862) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 105562444922920) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 882780298318872584) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 13422911560) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1008916274136809524) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 101164465160204) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260687)) (node (node (lf 53330676293657) (lf 1008889885857595416) (lf 53330676293657) (lf 53330676293657)) (node (lf 918844288368394372) (lf 8265060189303468556360) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772442787) (lf 936831191234035732) (lf 15772442787) (lf 15772442787)) (lf 3162431))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 9150611967044938924060) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 134702523793446) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7305631313796454940698) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 14161207443) (lf 14161207443)) (node (lf 12886352044) (lf 94561624293420) (lf 12886352044) (lf 12886352044)) (node (lf 123159329734856) (lf 6272586614173472079880) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105581) (lf 7674638261661448142890) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 1035953267681312868) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 16643981364) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312102422429726) (lf 6272586616372495335436) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3293467)) (node (node (lf 864779649745649816) (lf 8412634115505134338072) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 13893181639) (lf 8486511192379956658252) (lf 13893181639) (lf 13893181639)) (node (lf 61029942616135) (lf 792721498568917012) (lf 61029942616135) (lf 61029942616135)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p35246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d602980c70eb222143a0806b000e400a23dc08b08f543ce40c84eca1e3017c16580daa1df109c27350ed80de43ae83881e8a1cb06c403f90e4a1d3036417c50e7862a4032872c0f7062a40f2871c26f00260582870c0390131437e2cf857c8ec3031c3b090dd908621a435250dba0de1eb2863c0e70976431a86cc4b300a60ed420d83f4a1ab435406350d780a6106c1fc50d58eba41bc03547638ec6031a869c28905f1434602981390245433e06a82f8a19b197423150cb86ba0782123c0d5019e091a864d06f1039431e13184210e63014c39843198e6e0fe2189c31906263dc2862c759018d400e801823e90e3223443886c68f4b08f43d288430ee204a2861c05304a600f403350c186660d9285fc05300d2408e8118740a17b014c01f842d00d142ee1bf82f0a09b1694276500d80a6413442187a5047a004c003900ca09b014c3a487712099410682082408fcb219c3f250b981aa0bf285bc37d216b0a2417b50b381ee06bc0408333062a058485190450ef5406e00c80c720361cb2858c8430f6142be06c84fc8ff721e43fd48078fd2201a856c38d05f942ae3ad80c69f1f031c2738f8f0eb142a683881e0a14f014c06e809500d242968378750a14703dc0904269866609a2850c08104d11f5e44687d6a13f41143c8509d90ce1eba3abc8230fd21d5a84dc26b2133025484bc7b110861d5284ac2cb05f90bbe14482eea12721fc3f747358e6a208a4d7c111022a26ba848c2cb048d423e37286fb10fa2234445508d84d6403e80787ac90632234418508b8dba1b9418e825907013fb682287ac8fab3fb43ea487f910221fa844c761018d20964468824a10f0c141874fc98f523f24175508587021cfe39f87d4a10707ec1d45081829201c283fc4cd01b541f602e81c9025d41ee0a7838f03fd41e61359077818e406c3d55075910a1ea2839c8790f4141c63c8906f90f21d12832c05704ae4192836c055024540f602a903ca0d703bc0635069912e1f52833c7ab20920bb2832c03b00cd418e443874e9ee31b1c37d8f7110dd418604080570422413c135879f20bf221c3d55041a0821e8282ec1fb0755416e02b904ea0b3021402580a6a073012c0d04737900e1cd606387370ec51cae3ce87a50e561cd43a088052071415e3ae80c68e63031c3ac875d0e561cc43a08801207340e4035505590f22002829c7a510862012828c7bd05d9413e108823ea09b019c0028120a0970254175874f2093221c3db50478116131c06d5043a086031a81fd03f018d411643c876ca0871db4820c8790eb940fe3af8fbf024140f6063875d20771cc43b681288f7b1cd43de503980120fd281bc8850ed140d61158b08a02701548095033826201c2818c055007a039409c902f80ce3fee0638ffb0e8140b616b902b80be091a814c8670ef9409e0a68528a01340243ce5025835e0482811c72b0ed2048a810c8850f39407e44387788ffb22143fe501d818e1d74398880107e5406e443875aa0331cac80bc78d03c540561be84b103c2031c7fd878c82f7021c0bd501381ee4046063875d201f1cc43b681228edf1dbc43387a2a01b0484033900b8ed2402644287408ecb221c3b25001811240027d9c08b1f65401e39a87a4a00b012c03850038f4a031c39a8760a0030b4c142417d810e05f27ffc211047905f607d817c9ffb031c3da8ffb910a1d6203bc05b00ed3fe61668f929f0f01347c3488991121bea7fbc08702f91f4e1f485288e7b1cf43e94fb59f6a1f527fac215042e1b527f9c6d70c8e1ba27f8c15d03153fbe43e87c1911a1f0239cc87f0e721fbc1c0484785be0e022d5c6fb0b56211c445473f8e7e1faa7f6c73f0fd60e0a7f5c383063e3fa63f587cb912e1f2a423c88d108d3ed644b87be8f870c3c37d8fb50f853f9e1818239063921ce43986c6904f2204413482f905e225c3c1477582021b5239dc73b0ee93f9644b882e9fc70d1c1a4830905053f863c38fdf91021f0a7eec02f006217827edc21b05aa0a0a7ecc2d305013f5e16882829fab007401883de9fa70dc41a34fd18a4614740824fcf80b601c27c6c3bf1f193f3604584cf077e11ea7e5c2ed0f3a3f2644287b49f8f0d441a547df910a1f7a7e2c7211f870d5438440018012001400084b5082e0fcc0918fc190063efe433876e9f7b102c7ddc6150da93ee606680d300693ede37d884d1f6b22044474fb389a211ea7d8cb451f5f0d445e44fad837a05240ff4fab89b2036a377c7250ddd3ea625984ea9f4f06f40a482009f4b016c7d1c14f00e120ee442883a9f43016c22480748dd71b5c3754f9f8b5e3e7626584fc9f370bf47ccc0d504053e5e02d80749f2b016c22380749f270e7417e4f9189ce1ff47c7c88510313e3604584cf08e53e2e2d987088b5b16b43844f8381160ef47c14f898992018421b83bb08153e062648f809f0f016c22280749f0b016c264843f081501ce02d844500e53e0e24a84c708e53e0621f84fc9eff1bec1c0888b111a1fb27bec51f02a93dee1ac87089ef30d5c3844f778aca1bcc22c86831eeb15247b9c6fb105e3dc644b88888ccf199c7b7c2d505093db610982809ed721f4425c88d10953da634b87089ecf1bcc2b284590a993d962b0854a9ec713cc06d4f61820605e27afc6cf0c56189c16c82469ebb1bd4183835d066d093e10982d1049d) (ReplayFast.packedGroup 6 0x39c8325147842206f415c805d025e007401880f101fa0d344d78d051bea039c12b803b228e084402b808103723acc2918eaf083e01ac3a088850f3a1ea47ff836304dd451e682803b04ae039c1088081057201747d19145851609aa880c4a31f153e8e108805701021eb43d58879110e1cbc3a287a10eb60064035904f018e0fb420685fb0962102c7574c65810a02a405381ff0d2e0d5415449af810a0ccc81d817f0152029c10081ff0d2e1c9c1aa87090d92319433d89af16a91df617481231a363a343be814b1dc91df619981b1037a0ae402e812f01e238647d1803b01ce014c0de808106fa07fc0bf81610ef61df443c88670e8a1ebc13682e30286019a7d1c25d01ce0834078801d0666020415c808504de40ec3d5817f110e029c3db910085d3048c1748e9f1dae3bf403f81b106660b0c108826f0f62210c3bf8fa31b6a442c8a18ec3030640ec07a8e22a28701740de8149025d442e03f80f102c2061c7114fa3a0663c52174c12305720ba48858e9500fe423476080eb06fe450c6d78183228a3e8c7815145806e094414a904a80e301740385143a0663c0a8a0c4b709823c3421f8f0aa27f1a5c154510b85720204108908d221644fc6c58e81051a09ac3d588870f6e094484c513181c20a340c19130a27f094489f512ba256060c0c08d66a27f0ae40408211066609bc3d588870f6e44fc1468d9d01d642ea89fc2b901020ccc13787ab110e1edc84c8d9d01c244ac898c081066609bc3d888430eaa40ec0028094a1330ae484c512b9b3a061c704510ba21644568198ea4a217084415c90e3207603d4881d0331c51438e8198ec5030238a284cc0eb06fe0baa846c05d037a0524885504984d61eac3d8888710861edc3aa82eb012a0df4881503b810206c4199912b02c10ba615c8ed11d1a02040d8833305d23afc075903b1b4e0a340c1826d0f62210c3aa877f227d40ee8198ee48ef302043c9878f10ce221c3d7877921c540ce0258fa380ba44527b4d0490f550ba6040805d037a05240978029003a03c470c82e91b4e03841468041030e1db684c826c85d332141748fad1f4e416405487698e4e0d547b442e9810205fc898412382460ba47778f1b1d523c1c73782b700fe08443b48ec901d61db43d2cdc1051a060c13587b110861d5404a80411c551db675480f7035e01fc145804b00b640cc10882b700ae42323b4c7691b820adc03f8211051a09ac3d588870f6e038412882ec8ed3016c0258fa31e590ba61748e9f1dae3bf4731807f03620ccc07b80570586084418a903a85d30ae417487690eda3a5472d81b101ee0c543d2513d8362428c84f81e08f4b015c10582510f491db615c808104221db47228d7903620ccc070828d04de1eac3d8888710861edc3aa877f1cd644f47258183227f02540028160a27b0a34070814f04a20bac899c37d064944b61928ec48edb0c54108808100ae0ae43b68d8b051a09ac3d688790f4209447ff476d862a06d4108808100ae0ae4199912c8ed30ae47688e8d1ca2369c04081b1066603dc146826d0f62210c3bf816105df061c70c42e980b6012c89982e91d2a396c81981b100960ae48518769110a1e343da876d1d8203ac1bf81e102fe0bbc82c476d9f4a3c0a174c2e91c8a44ec860876d01d63a0289dc04b00b640ca3b6c315036a084415c90c11d020dfc89d88790ed944ee04087910f5a0784135817f051241623b6c0570eda448c6fa50c18096016c7d18ea485d308440408057057206c4199826f0f5a1eac43c88870eda1e843c787e1227603ac89e83151ffe0ba4860513d8096016c7358fa31c9544ee025805b206606c48518e6b2232392c1bf81e1227306046ee50a38362015c18a90a2a26744cc746513781ee44d602a900ea267012c02d90331ca203dc02a81b11da20ccc15c900f225144c689881608247048c7778f1b1d5234e4737813d1c56408e07b81af201b039c02b902320c9048e8068ed71da2346c7468e51066606c407b8053057244a43d688790eda048a894c081225144c63be88670f5e44a6106826ea01b0b0c80683151c8a398c67a8e5b00fe0ccc108826f0f5a21e43a29128a25f03d46ee512981ce37740a19064a01b0b0c8948d051d3e39140738257036a403409a8df4824704f40915129836201fc02b82c322523bf47318333042244b607b903b84de40ec3d651298586015c0d8807f22520ccc108826f0f5a21e43b687a11ffe095c67a80f7025144a616181b11cb6348c12b9128a2574274137512981ce04f4806509da13a1df23f3c8430fcd449e16181b106663ffc1b587a110f21f8a892cee5062a39aa408c7e9102141ae4428776a03303ac041906b0b5240643ac512381e604cc090512185b240aa88fc2cb05f144760de80daa0ef100c294475f818e1d7c433883f0af13dbe83b826e8a8f02247b74073809a01ca2a1c5470a863dc288dc4d50c5d44660258fa4a22f1d7c0635115829a01c2835c4b320d5444e0de8526a167015c8595111804a007c03ac44100e9443e26480daa21b132c06d510b825e00748405109859e0bf2400c37f03c11d76063875d10f2200486b51078ffa1d02882c05301061cdc86c510382fe07fa880c28905d543fe23e84f8a1fb427c0f45041a082031a87dc2bd1ffd43e63ff880b910e202a87bc0890592036a23bc08b08ed)) (q (ReplayFast.packedGroup 6 0x4182035c05300d5019e029806680db014c036406980a601a2037c05300dd198e37886628cc31bc4330465f8de2197a2a4c6f30a91058603f8160847b015c11e409980fa026204ec07d013909ae040826a82c701fc0b1416780fe059a1fbc05907ed0fd602c83f4812b01f404a445f8106117a1f9c05907e50fee02c83fa87f301641fc416580fe0592121c057048508fe02b823e8483015c120412980aa04a2092c0550249049e02a812682430154090445d81061172230c08308c1025e03e8096813701f404d426f810209ba231c08308c50cde37a83368a9b1bcc2a6454b8de6152a434c6f31ec90cee37a833a86731bd419c426d810209b2433c88110e51cce44087328f9f22043e7484d9102213242fc88d10e9204e44688128f0b22343c2472f90f21cba416c87910591e6643c87988ecf21e43b34849910a4312394c8850e512026442885e8feb221440447f38fea1fca3eec7f50fb91f263fa87c88f171fd43c54837909220da414c8491051205e42488168f1321243c443b990da0ee242ec86d10b9214e4368852902b21b440a484f90da213a3f0c8970fc1216e44b885a90a3225c42847e98fd221aa42cc7e910b121163f4884490471fa44114843908621a242bc84310ad1e6e421879a907f219c41f479390ce1e4a396c8870e591e5e44387968df7225437d487791261bea43ac88b0df521be44886fa8ff3223c37d46c790ee1b1a3fbc8750d8d1f8643786c687731fe41dc47338fee0ee200cc73300311cbe39780188e5b1cb400c47298e520062198c0e500a60cc23dbc33303620afc1b247b180ae43ea3d5c0f700aa40923bec1a70ef91ea60258fce8f4b017c84847a180b642023cec1bf20f51dde0448fda8edb02247eb475b81123f62377c6d70ddd11ce0458472815f021405740ab810a02aa2f9c6d90be511d6045847488f3022c23c424b80be092a124c05f0491093602f824c850f0224143428181120a02141c08905050a1604482848e9f02247b646e98dae1ba2333c0890ccd102e030840a825f0174097407980b601e2054c0850151029e04280a6815b021405645f18db217c22fcc6d90bf117d636c85f48bef1b642fb46ed8dae1bb21b0c0871ec105e6043817882ef021c0bb424f80be093a175c71f0e11048e16d907e818f048c0638eef1e363aa478382b700fe08441758ec901d61e9478d82eb1d923aa47838ca700e234e41b08e2a8e8b3f24135436184ae03ac0d3821100fe0adc02b80f5027e060401d90650e821d1444288790e521ddc3ce87a90f2200643be8163209e3ffc13581e30b8e141c19a86df051e15a47b8407180e205347964071809601c2175cf0704223aa403f8f1b056e38ac1758dc101c20a34020818721350bae7158ea905ba34e478d80e71e0e084403f82b7028641943a088850f524512174c6930e110b7602e804b2101031e09182e905ba031c74f8ed71dfa36d403f81b105860ccc108826f0f62210c3bf910b1e2a43b4083c05d037a052c09740c78572031c0838e8d1a0a362c74a8e8104ae01f4146821104d63da484c41078362041c02b82eb1a4636bc76080e704ae00e41bf8183028a0cc6854806685d701fc15c805d066608448a3826f0f56221c3db82eb04ae38246b3828d21310bae15c8d112262332a083c07f05723b4468d8ebf1b4e0ccc073818300720a343b640c7818e3a546d78ed11a46387c1058143030e095c0738057036201fc01d80f5057241943a08743110a221c39487770f3a1d3c00c816102c6025c04a85070662158c34587e0818f06f415c805d0102031c6fa8e8d1a0a362c01d80570422039c12b828d04d61eb43d587b110f2221c42187450f421edc3aa91491ffe0bac04a8131020e0d8409780311f45031e04081bd057201740d883332252084413787ad10f2031c09781310296452a063c2b901020ccc108826f0f56221c3ad87ad10f21e843a2872f00ae06c401880f1207645340738257018e413c25885fb229e061c01d801900d60fc4206840b1b89453e2fd84b11ace00e400c806b07e210342058e30a29b33840c38ccaa25302046d38e19051a03d40c3826d213a058216ec12305ba3a7c76b8efd00fe06c419982c3042209bc3d888430efe3c543ac90ed9d861df471149af828a078a3bec07f01ea06040b0475980ba06f40a5812f003a03c407e834d135d0b7617481230efa3a547688d2303620b74760837f0eb2387a647c5a9086243b2632c5dd0069278e2d181e88eb3039c09f81812152419216ec2dd02963c0a16ec1bd1da2021402e812f003a03c46328e1f02fe323c0a180e700ae06c403f82b920ca1d0444287590eee031c0b084b106ba036c4f186af05b9323e70f814304ae039c15c90650e8a21e43dc82f08fc3015c6478019047a08fc2e383171ee11df617481230efa1f848948d051d0237d412b80e7057204fc832874510f21ee485d512980ba44a48a3c2b901020844199826f0f56221c3ad87ad10f21e843a2872f0362015c07a903b0302344407382570076031c827801900d612c42fd83ad07da10342058ecaa2530ae40408211066609bc3d588870f6e338470480e704ae42ea3f0c2b91d1a3afc0d8833306fe1f8444387ab22511f863f083668efb020415c82e902461df410891470262052c8a588790f5a09bc1998ea4a2971d1469a8e292293) (q (ReplayFast.packedGroup 6 0x132427b4f27857a015c0428f2501d24034034874110923c9c25a80611e4540362188f248e8b38dc06387451da2348c8068e1ea2cf4104861500d81ce3a5403f82b700ae0d6c07a803b201a3b040d38181027e45243a087430e8e41ac42487650f261df40b1811903c60c1419b85030ac615dc3ed88370a91403674a80f522ca396c0d78135201945961c781bf029608140ff819920c9455e8ab84b500c23c2a8b0d069111145661dd83dea2ab00cc1f0513b90921d8c3a0880722c11d168ac825122aa38dc89d81311c6e1d148858d04a2ab45641288e3722aa44ee89d8d051bea04fc8855163886201ba8b0c06b00120fca8aace37018e1d146828e81037e0e3c10281ff033237d48328e45026a442a71bd1551c6e388c7c385191e3d38de8aa804b1c6e387c8afd15b1f2d427e2d181e3213e41b28aec2b70c023f2e7e5823ea2b71114784c5191e1144d611f8f558f4e201c1fb4e3780960ad48ac82111c6e44647408fcf026205346fa828b1c8a03cc13581a9226938de8ac9155009644ec12c8f871f2e112471b85191ea945661478e8ca2ab016c04280c722aa3b5c74f8efd1e4a015c15e807f1e4e1ea4098814f1d86388c0d380ed22b13c9e25b915b039a3c9a8adc4b10972036c16d8f28a2ab016c04280c722aa3b4474a8f0d00ae0adc03f80ef22ae1ea4098814f1d82387c0d39159830216a480bc849202d455e25b9157039a3c3a8abc4b10972036c16d8f12a2ab012c04082b522a63a347588057042203bc3d48f971f4a05347408e4503520a2c135915720be09648aa515781de419a8aad0ab1d6a12d42208eaea2a70a3c128913a9c6b069c3d687af20be41143c98e352155453e0759066a2770a3c86d90229edb1c3c3844e3990861a8a71ac1a71c6a060407a81e30b5241b47394e35896238cc25b84b91c6a38e40e68f6ca1df0a2c13550db81d643ba811c28f04a21d12718d02321391d1614782110e8a039c8a78e311b3a0a348335049842241d41379023865e0dea643c28d0072321a718d14f0e8a0a3c824813121b604c40a58e31051a359c8118d789c63084415a886b04d617ec3d6906f1c61412614782110e8a031c0df9049229e44ea824c0e7056a020414680392091436e10882b51b7a38a4146914921b609aa8a7d14f0e8a454c0a18e08a13b058484e826ea2a7442c3a2514f8e8a031c885914f028638a28a7c131037e0e3c10281ff033241940a1914ea2a341bc035514f827a37728a5c4d7225b0eec205508181ce10c48404e3181ce4524037912d0862107c7198f891c6144b6073914900ce00fc716510b8516442a894c7e10f7d442e07382b521991d1614782110102031c89481312216452c6ce828d01c21d141be912ca29704c487780e1227742ec6de510ba252442c89d8d10a007400c3d6510ba252031c88580ef227635246708d35037e04c41c781ff040a06642d785b3026e33d483e80fd069644ce1bd82db0e2544a688580e12252367466580e1054e0a2c6de814f139944a688580b3051e44cc6888211056a0a2c13587ad1d8a41143d4814d1c1244a47255133851e031c899821119c20ad4145826b0f5a411405980f51a6a42ec0a5906d19e9451e19780d906f544ce1459133051d451625180aaa267084415a826b0f5a411405987a90292053c898ce291cd644a607a906c8557367489582ab1c11449e0d780f720d9448e16d910f89ae036a155c04101290a9e1558707054d442e877828ea20b0eec21c83e2a1df0a2c87751019f7e41b287dc68f0e1143be1089067856a419a826c7b10ede1eaa7b6c2db01b50a3e8268ebf051e3db412e8d1aa15310c477b4f6d9dca3db415a80eb1b4e0a340c190a69edb42a43d4428fa09a3afc7b6828f1a350cc60d3818100760cc2147c28f1c3143b625080aaa1cb0eec1f150cd841a00f4643c26b21b6019a147c05301d6069c64382b50102060409f80f50076019c3a087470e9241ac42487930f7a058c0f185030ac615dc2a48fe511120a3c1764f6da09a3afc8668da703063b948548f6ca1c31a4415650a78086429a868c095212f425c1354f6d9b4e0a3475f80eb056a386402091331ed9433675f87a91dca42a609881a7029a394407b82b50516083489a826aa09b0ad48268da7051a038485450c7830e02543a890c5a08a41b285dc38f064942a670c81870082429e04a874d20ea0834135509b856a0834833d06704d5424637d87f3070541368128d1b04ba41347725081897213a283dc71d0dd541368128d1b01ce031c70c907b02964134728507b871e06fc0ff8205033241347289065a0fa03f41a5906186f60b6c827c71f0b121c4a826c03b01ea06bc09a904b80ce41063a0903720d940ee18e90318f961efa812d1191dc91e663cc87ac9faf061c7eb500f8f463efc0945003a0e61ec27ffc1390f553f6e27e910109f13f6682281289faf03d44494fc9a0a60fd27dec0f702513e8e0db900e991f014c6474745856a1d127b6c07d20953da602b90029ecb015c8204f6180c23ef278dc083218d225e25d91048e5701643954895835240c2449c2bf2075224602b912684d30204134488f81d243ba446c4b72099222e15c90ba910f020c866457f898a15fa442c2c321c9220603e90a690f306a4891407580c201d243ac061221d21ce0d490d090db01f4870486b857a) (ReplayFast.packedGroup 6 0x1de616782f882cb02340bf8187229a38ac15e8211066609bc3d69045214637747d6839d1c5101c617782bd0422020402b80c7190a3bbc78a80711a72332c6888333216602143bc826f19ea078c3d7905f00ba40a48558165096215dc6a581cb0a46036c6a182cf09863532038c2ef04223eac17780c7214e01c48538e6f057a08447968f15226e09ac1449059033a0e5c17f50a78422224c85980f522063772777cc8505de084477790259a72224c07a8ce09ddf321417782111dde3eae6e0889301ea359a777c04b1f4a32141778da79e5a084444980f51c51321606382ef190a369c6a4912b05fa084415e817f20b20a2413587af0fca3c541be8eef1eb33b240c08e2a9ddf0af4768c33306cd369e642817f05de0af4108808100ae369c69c8ccb066606c4042826f0f5a417c82290ab214612c467a8dc780ba44726d3c2ef057a08440408057018e016c6d38dc1066606c413787ad20be411485590a3096235e40de81491f5a036c452839b0691369e15e82110102015c82c804b051209ac3d6905f208a369c7d68fa51e5a428c7354da78096021402d87a90f4207c406d84b12156346e0d881af1cdd32160bf82ef018e32146a482bd0422015c6d3912b1e2a0b3c0bf808120b2346c14482a3054a3e0413583490cf2417c8558bc706663d3c2618f489b4f0b3c15e821100ae3b446d38dc69da33c54167817f057a0844040805720b20a2415182a504d60d2433c905f21563bbc7684f158362069c7644eef89723d3c1998bc69da33b340c08e329c6b41148514dcb82fe41646a4cd1103023382642c0c7059e035415e82110102015c71a8203190a16bc6a48d391a9a352c19981b1098a3dba6a4c0c7059e035410185af1f5a346c6e08dcb1b9235e426288849a37012c7cb84f50151321606a81ff0406031c1678081190a369c6a48d391a3635326a4c59f059e41640258289054a3e5c054826b081a11f43d984a7104610ec27384b9096a3d62642c0c71e9635246e38c8506663eb40a782a3054a44941a48f149c6b0bd41ce8dbd20b234d26d3c0811b82372c68dc333036212e47b74c859a9241646e344e388fa025a177c0c7190a38d468d8ed11dde0afc2718da701ba3c7c74684e305de369a77bc5af04053afe390871489c7031c2718c85859a42b477244e3990a3b447468eef214e3a347688fab1d7e3bbc15f8c851c6a346c0728333034e1de40f190250e8201fc034840d0b3e014c106826f20be42ac25884e309fa3bda7d5cc85018e3b447468e191f563bbc86dc2cd1ff30e4417e4fab81ea08344494c8582fe3a346428ebf03023862642ce351a36031c7728ed11d1a32141ce90a91dee03a47d58ff91ddd3eae10682bf066609bc3d6906f1f5542a67cd82ff0b660a8c15287089f5700f40348fab215143460e6837aa17f15840298849219a15dc1498f74a14f00140038892a04b0ccc15f906b20ea3f6c009826e87270e4c3844fdb866606c40b04fab881a32141ce82fd05fe03641518fda9c6b3a340638e351dca369c7688fab1dde40161c68efc9f5738641068fd69dfb0b3417e4e35818e3a3476890251d7e3b9477e8e351ddd3c5633c8b809df70dbc06d4ef9859a07348864ef5839a32523ccc20d04d61e641194ef38bae19ea71ac38d059a0bdc144805b00fe0214802804b029a3e5c70c8e51041a011c07a80551c6a02d4076826b1dee1eb421f84450e5e3bd41d78ef29c6b394402a8e19030203d416681a700b601fc84f8ef9039a443464a8efb058238d41354efd86660afc0d38e1901ea0604106909c9daf0d64147c691055d031e063828f1e29048e0e4805d02453b0e2fd840a9b6b078c04b87f7a0c61e3a147c0c7051e3c0a1dcc3b90fed325616d8faa8e8b174433d428f818e454c75240c7818e1d141478ed71d3e3bf46da8c951d860af40c180df1e3f0a448534c959dfa36d464a8d2f1c46050c1298f1ea04710c485f4f29807203748684f1f8072037410882bd00ce1d0483a8e37852209aa64acefd057a36d43ce814f02fe0a4485380e31e4a01cc78f85191c450a3e3a2828f056e32547948e951b1608446fa80eb0312010471b4f2984a23ca46d7818303a2066c8115067834e01fc8ad8f0d0b52455c80b5023852a0a9c50b4f2984a2436a791c19b133938de14690d0992b0a3c15b8745018e325474a8d8b1d02084414680e11c6e341412b90669c6f1e740bf90a6992b0a3c3a280c7204636bc7608c951a4638dc0a18e1e9c6f32546918257071e038471b8e5b02960c9271bc03900ce1d0481b9126992b0e3c0a78324851f3a341478ed08e8b031c71b87451dae3a7c77e8d2f192a3b0c8b291471e4a094c8b280e5034e01fc15e821100ae02141ad8f2300ce1d04835902120ea21243d8905b04de12c418386df22d2398c18f805d03921f3406d8e2310620b6c07a81811e521ca40b18505098a158c2a4516981ee412a791c2bd0422015c01b803f1e3e1284055828904d621ac3d6905f0bf641bc8558f8900de0fbc7915165827e388a8a3c0e5034e388c01d8181086201a43a38793208316a40f14c959d3e3bf48b28e631c4604d401d825319293c9e8368fbf0031325603f81af1e4e03dc15e8211192a41040364c95871e06fc64a840d22d205fc0cc909d228e3f6a8b4d16b009e45a28b5c0a9094245a62158f1ea01b)))) (q (q (ReplayFast.packedGroup 6 0x3b0219ac17f07963b040c08e1e813701c474a82ef018e348c04d8f03059a0e34270833505ee396c70f8daf051206bc07b8041218d0cd670f90db1d8206042708e5b01ee06bc02d8057010a012c7cb9067213e0b147878ef51e25026e06380711a460bbc78383351e063a5404d8e1f1b5e03d40c3879d13b206c4161805b00fe015c3b590ab214612c472d814d1f9e01e400d914101b6072c787479d9d2a026c6d78e1f030e03d40d882c300fe0b3c7898daf1c3e015c3ce8ec113b21e3c85581e30972130c2cf8f0d1f023c2a4ecc04120c61d9404a822502311e7670f8fa5009a3c2219ac0711e0e031c69182ef1e063a5470f809b1b5e061c19a82fd0a0f03541678507033628a433c869105fd141e0a781ff138219e438381a0866b3a5470f809b1b5e061c1be839d1d823c8c89e814d1cb5026e70f81b1009640cc7d28f971cb63b048518181206e456c3c690411e1901c617780c700e2026c166879d0a0e0cd40d381a5059a0af4861874120920e447624507866a069416682bd071a41243a090c289bf10e42054335a1b6094c15e90c30e82084483a826f0dea0cd476285071c510d7e02e81c901b50cd68618741057a084483a826b05120b34056c38d05ed026e03882ef057a0844063809b1d5202b419a81a5035606e40da8e811d66391426f874120ea09bc1af83631d4a0e740a589d889bf362c01c80691d4a0e740a584df07d716bc102433580e2026c06382ef015a0fac19a44df88623ac219ace811b1600e415e821109be01a43a0874720ea1e4c13582891e2a0cd226fce811b1600e415e82110102015c6fa81891e520a2419a840d0f1e1e348318849012e12c423e84df09f23ac21f5cea91d4a362c01c82bd04220e741f580690e8241d4653826a87d73a941ce8d8b00720af41088df507d6391468d83ca87d7103415e82110102015c18a80f302421dac3b88fbf0e5a401c88b83ad07d6090c2588ec31d5d0fc61ce814b137502b675480ad04a63eac3a083f09f570af4108902120ea1ec41b1826e815b3aa47d58e8104a63a9415e90e71c8a084405683f10e821d1c81090750f261ec4865826e87e3019c01d8df4815b31c415e808100ae05fc86690c305121d04056884907e23f5c75884a305fe40561cb87089faf12d425b8eaf0a463aca7d5cea504a60e7475482bd21ce39140de814b040a3d3e38f85890e2d37168528096813701c417782530135370e41184ec9a3705fc7948ca785120bfa1e5c1bd079514166bc8fd71bb90fc61cf82fe87df072c09743cb873a052c0ff433583c20df417f409b80e20bbc04d811b079606c465382bd0422020402b8e2b01ea00ec0338741204241d439487b120b609bc2e386df066a1414363873d063d0f2e1778071057a0844040805707e20fbc13786f506660cd46e0803900ce1d043a190211092418c3d8905b0dbe38ac83583ca87df0af404080570f5a417c83790732156019c037905b096200fc01c840d07de17ec6e1912d1b890fc606382ef00e2026c68d83f11d92329c2838e2a9e9b1a3c33d4f499fd20e02283c2bd0422020402b80f50076060403387410e8e41ac394879302c6078c28390be87e3021402e82bd0422020402b81bd1c5603d401d80670e824084424872920b612c41f880db1e920b3c7a78523098a3d3268dc2bd0422346a1e5c0f5030e1ca40b180970b8e0fc428383cb077139be6de8fd71c51026e15e8211013639bc68dc33304de1eb483790c28137346c07b916680e30bbc063807101360b343cec79d05f93e8e33d88cc9ddf436c740479d871a3a9204dc09b0f39372667a8d35190b07241c68dcb19c20cbc13787af20521df4688814b040a07fc1a990648f3b401469a42ab9dde0bda04dc79d21b6026c64282ab09c3053483e801d1f9d026e86d805704220af47d5809b1e3e0aae0c18ec4813702341668081071a0bdc895828904d61ebc82f90b10f2642ac3aa82ab012a026c0f18041008a13847168f871c65352e0c38e288f3b0af4108879d1b92352c6ce81a72256359c07a909d065e36f46e5c1c9059a0e341bd4d4b8392016c16682bd0422020402b80852066036c2588ec5034e352c844911702fe42c43c981e1216e09aa6e4c2bd0422015c7d58dcb1af236f407b82cd071a0bdc144826b225642747d1832f21a237226e5cfab200a372c735808500b60b3415e821100ae03dc84e832f202a073479d8fa321a609aa80ac2bd0102015c80a8ec49b9740147d582bd0422372c144826b0f5a4114898501581b640541bd4fa381ee3e8a7d5c1a7035e392a3cec79d05ba36f40a48fa5003a41f23cec79d02fe38c46bc804b1f4a39aa718c1bf07220b3415e8211035e03dc718479d837e0b343ce8e6b057a084402b81af1a9636f2777c28904d5352e02d8081010a416406d8289096241e2038c2ef057a031c0388ea91a0a352c7408eef1b163c7c78ac1891be93bbe71b8d4b1d020c546a6817f1bea21e615e821100ae21e402380f30ed61dc43b2905f200e046413582250f61353615e821120b20a2413587ad208a353471bd1151c89353602b831510f237d26a5c2bd1a9605fc8608f1f1b15352e8608d8b1a9639147d6839d1d49352e18a81b51bea0af410880f302421dac82f8e3680e30bbc06380711a963214046912a9a9705946424d43859e0bda642c2bd1e3d) (ReplayFast.packedGroup 6 0x194c32e8fcd1d3d400e38f87129fdb0ad410690ee9faf130c2ff83f49f570364124801f1f2d0f9e26783e69f2b06a482181269edf07141a182d306f53d661a1875a9e973f7c3f74f47814a068a79dcb7f1e672a8c31d8b769e5b1c943844f298c921ba2791c7251e3b0c8c37543e7877e102a1eec3dd00420f9a78ac04f09360ef41ef44938ade0f3c2494f13814a05c40d04f118e4e16d2331c86f10ba198a787c7d91fbe421a786c2791f8d3c2e2e886749e1311ac2ab4f078baa00d2781c5d50ba600d2738c56d1ce13bbe0b88ed78a121562766c3510e1139ae2b18e6a9d97424c1c141ef83de036a764c2db0d693b1608a818e9d8321744374eb586b60e0a757c2790ced3aae2c987169d4b09e41a24e73860a0cea737c083010239ba738c07f00fa07740c64e6f8b86198a735c5030a99392e02b880520aa401c82b800f047d38de04184bf109138d604280da9c630d5c06d8085033d38ae02780a89c530ccc1b54e1fa0c61ffa6dbc0e901ba039c6db4e09876a10846e4c3f51b83441c0354da7838244326cec189012935e601f80e704c610b40354d4d8bae19d26a5d10700d1352620f842b1e3934e602580a89a6b0b3c26686b49a3703ec8a14d118b2232962848556991b070c07d8176990f1a5c2564c858aa20d82638c2cd05f1319604a87f703c527660268f94938306d418a812090f3095c885479d81ce095c15e8211190d1e6628485810aad1d660ac812e8e8b038c02284870131187e34687448b6705dc0bd81030aad1416145909a87e30af41088333062a27621f6c1bd072208121cdc5df18c90cc630f86d485470a8c38442ef81aa04ba0b2c5890b69031e1e183c10da9026e04082bf06663dba038c0c705de01c405a809b02ca348c07280e901ba3b047868daf06623a52155c2ab07350cc686d83308797402411f433184a6082c78381e51cb63c0c0de8c8d073a052c1e58205033216bc2d98f8b054a0bec167871883cb0c54851876f0479059604d807102ca3b0406f80ed1b5e3c3470f804b22bd05961778071013605946d780e31e1a0cc406390db03c90cc6781814f00f209542248f1083cb026c74a81651b5e387c0c38071016a0bbc06381e507da396c0a483311e050fb6783831521461dc480383f083cb0e74781416581364464781409b80e202cc05a82ef018e059407280e901ba026c7408eb11b1637d41298085007607941668391037e21d48248eaf0e82107c03641e59d5207947228ea5037a31c41ce814b079608140cc879883cb0c5407987b10ede048204dc07102ca037407280b505de031c04d81e51b390e8e41f857c83cb359c07a81e521b637020f2c2110666224c137817f0f5a41148518505079639ba04dc07102ca031c04d80e521b64014762409b80e2059407480e505de084405880b500ae026c7648e091d9a0ccc07a803b04de1eb483790730e5e0eb4129806d20b610341f685fb0a0e3b2a04dc16505de094c038816501d202c405a82ef018e079404d8e2901ea00ec3ac8f2c87371e741d1839b0e111d661088057066609bc3d6906f20e61cbc036905b075a10341f685fb0a0e3cca04dc0b501d207941ce809b037a0f2c0a58199040a1d6465287999f160a9417f475984221d6204dc0b501d20794058809b01ea00ec3cc8ca5073a21e4854809f05fd21e665282ab21521e760cc8f8b05fa0bfc06c80a509f51e661088057066609bc3d6906f208a41cc397806d2146416c1d6840d07da17ec73885078992102a04dce2b013637720f2c2111e9638cc19980f504de224c3d6817f208a428c73983cb1e71059603882ef018e059468281e51d52141c6c580df1ddd141e02590c11d0203b4758850704aa3e8475a45079d0203b475881e51d5237d40238ea500960b3405a838d1f423e1c17b8eb51d560a242f3879883cb07946c580e301be3ac47408ea5029e01e421f844905223abc75a860504aa21aa0f2cdf521823a046a6817f1c6e0c5443c416580e20bbc06381e502c90aae152914483cb084405a81e50556453466580df1a2238c46e442aba00a0aac6de80df1d890aae80282cd07220aac7d681a106b20bda155cdbd1a9638c473541e583ca338469a80b5016603d410882cd071a321467a90c5016a1eb415541e5810a0b3410880b3016a016c86d90051d8a1e7477c85071e7638a414482fd030209ac1be87af0f26168c0f2479d9d8a03b479c4507859a41640ce838905f50596177821100e202d40638165204a141c4e0879d1b4d27064e080f51126370406f8ec89383382406f8d668f3b40cc3ce8e2b1d9203b47a58f870a323d1a3cec211216644bc449450785de031c03880b502ca369c1778211018e01c405a8165204a0e7488c850703420d6417f4507829e0e7485c81fe8663141c4ce89c11dae0bda0b2c21102ca44ac7ac833304de1eb482290a30662438c6a4416582fe059468d879d1b7a0b7469a479d84221e7469c4d1b84220f2c69c91191b82346c6bc4d39842234e467a8d1b8666428c653cfed04dd2766801826e8f3b36f482c828904d61eb47968e351cd50cc689c8e4a81370c548264071818e01c404d90051e05026e0388f0300e20bbc04d80c704a60cc219ac59f09f90cc67838e951c3e0b0c0d890e71cb60cd407a803b00ce1d04835902102c20cc41ae83f1841608f2198c3f10662)) (q (ReplayFast.packedGroup 6 0x138a172c1bf0da6052c294852709aa0184663838f1aee1c440a781310da20ecc1dc807f035e03dc836876b20be407c3948e3505660b9c17283371a3a2b1c25180e7202212fc22d8fed1c41128e03081bf09aa38d416684a31c492b1e0988061037e135471a82b31a3a0b348368fbf0e8e1dc4803803b158e45246938ccf0a323c8268ec0e909664042667c131077601840df84d51c6a0b341598cc709463bfc129806d20b610347614ac7807601840df84d51c6a0b3416b82b3026241b482280550e222b1c76e84bf20ae03a42518ed8958f41b47df874701ce1cce12e80668cb712fc808433785ca1b44369814b0a5206fc1c785270e2213540308cc707720ecc0d780f7026241b43b5901f05ce15046d4814f1aee1ca471a82cd05ae3efc3a3807f00aa0fa42ba86cd06020d6c038865b20c21c3c101817f0332402438490a7158e00ec2b185030a9220cc41c87dd066e083439685cb0a321cca563ce231c5a3864073803f04ae019a172c1bf071e1b4c0a585270e2214a426a8061198e1b441dc83b3035e03dc098906d0ed6407c17385411b5219f40a78d770e5238d43b8884320be41141728ce106ee06fc36690610e1e080c0cc8709214e146469e42e7837e059c0b1832f02fe418410142e580c206fc26a8e35059a0acc0d7807f00aa331c388814f05ca34846d98d3285cb01840df84d51c6a0b5c1598cc7071e1c440a78ccf20ae03bc6938d1d1a4a3544108865d04d60b941738ac69a4f13542514ccf837e13540308cc70e2212fc22d8fed1a4d332e32e86a2998f022416980da8e5304c407b81af20da1dc4421876b203e01fc0df871110f205fc8048163065e15041bd82b305ae0b346c787291b46333c6638da9199636ce32e84bf0d4536a67e68f8d0d1e19da6d1c0f7035e41b43b5901f02c615047df874700fe039c8088da3007e00ec6b78d63097e3e0c6b34da381ce01a42068f9e9b1f368c6ae8cc90a3236cc8b38db7086e3e7a666cfbf0e8e430a43cc1bf0b12080a394d06d1f7e1d1c3948ccf199a03bc83247299b6e419c01d914900d210c46d443b987660e3c369814b0a4e14a40a783b9061240b41dc833d067e06fc6bb87110262196c8498d8f059a316a32dc1bf00c213541bb8e34877306fc6bb871107d204c4366830106f6418415982d7059a0b4c2c9870f0406363c0cc8709214e0ee432d811f1bd6146474e465b99a6146468143b9893a3e3208fc0e700aa0ee46f88df91bd237d46f3803f08560ec4040821100d21d0471b811f0e510ee61dc85191d250ee607983b922921d0401d80550102084443c831b0e523adc1d88eac87731464745431b810200ec07980550de2196c32e8e8d22920c6c10887410e52146428983b89b1f35fc6c08cc11b1e35f482188789aef04041a08cbf8b263fda62dc1bf197d181e07980f71aa90ece0df838f0da6052c293852900c213543038c5b076635dc1668cbf86f6162419e83410ea90ece369814b0a52018429384d5029e0e3c0df8e35059a33bc1d980e91cca128e0df8ef7033216bc3668f6d094613ea1d9c14b0da614a403081bf0a4e135471a82cd05ae39340a78cef071e094c01d87111cd20b4c72b82b302620c041ad8cbf0766080c07a81931c8532fe0a586d318d3162429343b38102084402b8c6900ce1d04810872920b60eb42e385fb0dbe1804205831f1cce1f3421c88710766398262dc1bf1baa354c1668e348c0f06fc1c786d30296149c388852900c213540a7813106020d6c84082b305ae0b4c65f8dd11aa6374c6688de304ae039c62d820320c20d043034c5b8e22378c26a830106b6064c303cdcd007a03e603387430102084402b8c5b00ce1d04810905b0bf61b7c3038601063e37843e6887101f21cb41d683b3081610e46ed4cbf82961b4c293852909aa018484082d305ae0acc0df838f0e22053c098835b213e41842c9870f197e080a6b9c1011fed32fe1808cbf033242a472a4cbf997e35d43638d729cab1b4c29486cd0e12395428c8e59214f0eec02784a501561a541f24e558da614a429384d50602429c3638e55216e1d0c85986530cba3f3472850b78076427403484a3081a13da363c25722921d04810905b0dbe0c7c39e910b0de2171428986c6a14f1b4c294852709aa33e48538cf7097242dc329865d1f9a33d285bc6a310c242ce82f8feca1531b4c294852709aa1b3407780e719ee32fc38490a7894613dc21b851919e542060df838f06f60cf41a09080a13f0d0419e86d3029614a4030852709aa0ddc840509da29201a42188e52a1371cb43a150938b021d52840c38f037e38d42c487558342080a136c041056a0a34840826d0f5a42c48378755206602540c38ce6a1030a343298fcd210233e432e8cf4a1030104819874320c621b404a8481030e391283ccdd31bbe334421882b5051a00e4034874120ea4284108902b1ba1419e6ad8d6f1aaa35a404082b5035e03dc832c4b92021410e329865d1f9a362a808c05520213a6e02080f320661d043a4874b20ea40dc3de882320da03040d78e9b2056410a74dc257209a3a6c14682112141413684082ed08fa12041468f8d1d29410e747908108fa12047c68e8ca06710c4034502581e6061c804c1af218a1dec0b04e87901240dc83a80f320da030406181af1d42402413786a7042217ec1248e86a013) (q (ReplayFast.packedGroup 6 0x21c465891d02ba04546f64db38e7a220a6d1c5890b71363e18287c29a130d746844d8d8116021c284855c9a3b1c844614d098e42252a436c03900d242944364953929200a4064812f023602140438d1d1a1236344a987010341363601480c9025e032c042808706f60d5c6a8c1f7033d34f636e8307061e40c418f4d338a6225a2697c53112ed254e4a9835703ee0e9a49ac53112692536298894c9a4f021404381f9033d254e49d8953010a021c69081d1033534962988d23929a0d7449a4d218dba0c1c1ae8fea9a1300a4064812f1a3a25240658d070e020d641ab837b1a11347604280870296066a684c08501121bac49e8955121a0d7478082911b71341e0428087034134160428087033d340e0c481811b1933fe1448cf981960be267bc6f310bd33d639286ea99e7220c3724cef9bde06246c24ced8302060c6b04ce79d4636e40c38e2699cb013c0554ce38536217a670c21904361b5266fc081056a422226fc3bb09bd333e25f83b50c160fea62dc60b07f12b1e76b847a90f3020c25e88488feb0b0c0dc90568f3b04f409347558b4215f2399c29d01551b1e0df80da8cb70e7417f44e38382036a22bc2c905f10ee626484f8876706fc166839106f50cf67b586e4823f017408f4337998e036c043834a8637120423f8d6285cf0ed425d841f1a960fca172c13d1aa509b633e868f08e5047e030852a81f3135c38940919b820fe2005c38f00160c92047c65d0a0901c6312824880171b4436981bf029e052c293852909aa01843888d77198e0b9404685931b5203e40058d0519a633fc68480410582197403883b305ae0b3467e8d01042203841469097013101c626a847d09021214683811f1a05002e098814f02961b4c2938529037e0e3c3888d7705ca164c36884d500c2331c6d480f9001606bc07b906d0ed6417c80f82e700e2001c0208cd919ca3384160865d04da02441354071835e03dc836876b20c602340df84d500c2331c1c78711011e0c6c6708d23229a409404e832f04ce0dec16b8070863706bc07b906d0ed6418c1369025030e0cbc04b809d06f6038416682911a4109b60d780f720da1dac405905f00fa336467282c10cba12fc22f9011002e03841378cdb065e0b341bd408f837e13540308cc708fa023c6708481090a338c66f811f8b5e10dc27b408f81ee06bc03e9025030e0cbc1bd82b305ae0b340478d211a46038422b9010811f41b43b5906320be01f4047809520220a3422b8d2e811f023c0708d2f1a261164108826a801706fc26a8061198e0e3c67a8cd119f233b46738041030e0b0432e84bf001633dc2d7811f04da11f424284f7086e33ca136c097013a03841448cef059a0bda08fc74d10121a9c28c85fb1f1233ca005c4bf0cba0b040718481012e1d3483a87f508be118400580171c6e057c13740f98da21b4c0a58529037e0e3c293871109aa018466382e50b2636a40a781310072037408f831b066e03e419e848104da40ca19ec0391cc63774166818708620ee2136c74b10461d0c83180dd0072025c0bf81870406378c2cf84310972139a07cc0dd00721b4436985290a4e1c446d480f91cbe396c21884b9090201a486484e881f3137406e86d30a4e1c4429484d506020d6c07c82d7042a09b207cc28d056a037401c833d1bc6374412b80f8867b037401c81870e524272136c4dd0da6149c6bb87110a520dec197826d20f10cde172811f063606fc1c786d30296149c2948d77011a164c19b833c8947140c7bb433781ba1b440df838f0e2213540308cc71b52052c180835b05660b5c16683371baa39a47318e57030e138a19bc13109463bdc19b8ddd1cb61b1c72844a39bbe39743638e52866f037401c813102fe0cdc3a8906f00ce01a412b840d1f3e394a19bc0dd0072135404b8095090a0a3472c8e5d086e0cda18dc6d10da6052c29481bf071e149c38884d500c2331c6bb85931b5204c47228e471c82197443c84a306f60b5c1668e3f0f3a390a08fc2e501ba00e40df86d3029614a4293838f0262047c18d8481096640cc3a1874b20c6208c04b817f0406167c21884e687670e3c369814b18b6149a19ec37b0b120cf43aa431b8766037401c86d1037e0e3c38884d500c2331c6bb85931b5237d474a8eb7086201a43a087490e961ef4411831b06f61624197830904063a6c743817f07730bdc144888086373a5416080dd05ae0b347468e9f04ae413208fc1310da6052c293852905ca0ecc36881bf071e1c4426a8061198e35dc2c98da907d20c041dc80c110f205fc251837b05ae0b3408f865b1bea3adc038831b1d3d047e1f484d51d2237a47428e97023e452421b874320c60cda32dc0dd0072196c6fc8ea11d1e0a348a48729a14a025232dc0dd09c7197478f44a3867a02340d043b981ba014c03e83b909461d443a6904520da03cc6fc8de91bea0b0471b44a39dee05fc06e803909aa0cdc2068437012e01a43a0903720da03cc6f884851be90ee66fb8eb11d2e3ae407982c10cb50ece06e803900a601f40df84d500c2331c1c787110da206bc07b906d0ed63efc80f90630e8e0b9c0348541081a36a419b83b30772128c1bd8589065e080c0bf900889470acc16691171e4a12fc79543b98072037407b81af20450ece01c80dd01ee06bc8368fbf0e8e1cca19bc0dd00723bdc2d784f702fe) (ReplayFast.packedGroup 6 0x237c065802b2056051c49d88f9131e08e477548df828e18c446f86ef11f2263c31b899a91cb1c9437448df8c62032c015902b028e1bbc4cd88f90c7e18ec4af898911b7173c46cc4030c550f2e1e5806a9147228c4a448d78c8a17c2454c6df0b8a3dc2451c8a31152266a469c5c11ee1231604580870ab5230e015902a9153051c67a48a39276242c29881471186234445182670d0a0c1c04280890ae235ec6d581871c39228e48585310116022445189770c3e25d4117891c9147242c2988147118623440428087118a22a44b280931b0622fc45148a98e4e14e429a88a912b623360fe88c989ea16f2462c90b0a62230c46888b712ce051c04280870126360c0ae88bf12e122de04580890c3e0214016801b0d1e22da461c89b12f922ee1ab8d0483b738046f681831abd051e08481471292076c48548b7895a12ac27a83e283b72294065802b2056076c49d48af8d2a1b6438441db871a0e7404280870336234445d88c90666076a452c08501120a9a450c303061d051e0a3894891370d5c042808711410e8625f8760870f23e431d898883b7021404381db1191051e084814713360e1c44d83a103fa0ca21d0c39907420e3c065802b2056022c04488af1186229446f88b691872364112890e914b021404488d70db21c2434988d3012636846ba83151b590e1e0a3899b113623341c388c3114a22ec46848a58512032c45b82f9114922de1338d2e914b363445288c50d1e1c8445b48c5918a05744b148c3918633fc46d48c381960a240428089010e35fc14a82f91d210e1e0428089010e0e5c1c388c311b702140438291051636021c3c387115e22ec19988c8919b051c44d88d10116022446d88df1199236e04580890ace057446d88df8c3e235e46b8225045e23b246bc8d7044e248246dc92905122534182822511e2099c6bd48d391ca089448b48cd9176099c46648bf8116021c45f48cd8116021c4b688bf8b0a156a45dc0891a4a22ec0c181871bf922ee69280850112356c0c08d92916f022c04387090d96157445788bb1236089447348af916e089445748bb810a021c0ae8c5318ba062463748a592e223440428089010e05740498d81051635fa451cced119922860fd819e91370d5c04280871aa20ca20a3c14706ae341a0a3c32300363f3c08480850112021c39d8147125a228c45d890f060a0c3c3e38789113623ec45d85710192022c0e88201031605743cc89329137234c486838f1bb11cee39d810f022a228239dc89b022222da0a3c3230036032c015902b1f9e042445288bf113622bc0a3873b028a229e09d8cd08e7737ec66a8dcf062a095c701838d1bfd051e18388b7061e1f1c39d83231136006c7e78089010e07441c78147027a237a452c3230036032c015902b1f9e042445388a51222236c181830f0f8e1cec49581d1073a0e3c0a3813d1ba2095c6ea4147828e337418a8cd692570214043890d11f704ec09e8cd4914f0c8c00d80cb005640ac7e78109019202140438d8d114e23ec100890d1256057429989689257021c09e8cd2921b37346a981831b9d23ee0848725019a00b43748f4f209e16241c7852b0b6e186421e840a91bf3764469cdd306663732453c307010e2284453830f02ba1efc6e68de720d20c5419c482b8f9220aa461cd7f052a3a42459c1f70651076e4aa83151b9a38f40c48d70821303240428029011204bc4a981db021222cc46188d31b960c8c47d892b044a0a9c48648d39166076c67a899a918700a4064812f118633d449a88d291870c8c46188d2916704240ed8953129200a4064812f01960214044837b11be230c45788b7044a22cc17e82a68c27184c36a48dfa0f6234c0438d8d12e6057475148c382962322084c1db12a6252401480c9025e04c4065802b010e0d6c6c6894b118605746848f4f0406348c49e86d70e3a1c5438b86e90dd6147c291814d20560c3436a861312aa015c46f892f121e07746f28cfb1cfe107c08448df86ba237c11c894e92ab02140438e751bce06246be493d927a0d744aa4d098e4234226bdc6f522c20cea699c3551a3b021404482ae9a130324014812f1e3a076c4cd48c39176234c1ae88c31a3a3c724a5c973126634241ae86eb0646252a427c86f109e17aa692c0850112021c6bf8e77031237a2679c4bb1c111986760866099db05744b64ce78dea217a4a6c9930d0a242a49ac085010e339a465c9890d02264a464c085010e24d446541db819200a46c6812f03b623246778d32926b33b470181871b2d23264a48953119224cc36e83070236032c064808506f6252c1ae8d21063e33b419c87d70f99076e06489531292032c0ed837b129a3d3c49a494d929a3d3c692494d823633cc0ae8085010e37bc6c281891a423d3c4a64cf38dba0c1c37a808b0112230c281856306ba0c7c3e687d710e2217c7ae85bf0cfe195c7d141db819200a409781db19df1c9c0fe8da2919733bc73d41db92a625240ed8029020e36da0edc953129224d41be80c9005204bc098811b010a021c6db814d11960574298891d0a6a04546aa8cd31a7a379401c80dd00d20d8c87541138f9233ca084c08b010a01ec0448087022604246e08d7b1b1635f46608d7f1b12076c6dc4dc1811601ec0448087031239dc7408cfb1cea39fc06e8db980d208441da909a919714c44654db78a62))))) (q (q (q (ReplayFast.packedGroup 6 0x14c429a8beca1370c0c89488a091af0f5c46b5099838603ec0bc505b86e2416a84bc87d0dc91aee42f87f910fa3f7c35d86e4a12707740c8508383e20c8c1d346638b8a198a7a5c1151e95420601a830b20f3143436a50678a1a04127a5c1dd11423d2c1c2506588063a1a830c02501a20a1a82dc7210e2d3cb636b8f2c91530c0c454504d87ae17da821c3db0bed40ce08a8a84a06306ec06d502587b612ba331c6f10cc52996297853114c9408e297853117e5406e16482fca02b07740c55013887a18bc325500f83ba2f6a804c1bb04053fc63408a7c98f316842d48c789fdf1b141874feb991a14b25aac6f50de22d527e9c52f0a622d927e1cb770d022df2632c0df18c9026e0d8809a991f03a46474e5d89a6397239bc4c10e6d35ee3818d7a92cb071c4b24fbd81de0bc23fac0570fe926be07289ae8eab12dc3aa4e29857e38a20f2c2c303c93ee612c915c912f03a444b4b6189ba2d8264ac08519293e8e3488e549f2b0b2c6b84d3f884234fa4aac1b312a93db60fc85b898b7130c62d4f6b859a1b1a7a9c71f1b453d4607b90089b3b01046ce4f1386a63c4a134c2bf04d12236076888c911703ac445457f837215fa440c03911013d1e10a824a9caf0b2c72b4e3f838e38fa704c0411c113cf61678f92921f1a444874f2b85b201c277bc1c11ded3c961a78fd29e171a347854551838e1542790c71d0dd13c7e39186ea9e0b012c7cb4c85838e32123bbc66f0eed3c0638e87148e9f0b443a74991924e2644348868d12123bfe11789869de71bfc3894edd8c16349276cc1710ab53b5e0b88ed58ab23b06369834a9cdf01fc0408e729323264473789269d73136475bc2d501b539be7378eb19212089447b4e6f8de219fc34a89871d8239ba756c1fb0b753a8e1b887149d430b2c1264e9d818e141a74dc5d10d1a17ca136c26d0ced366e09c8d9a9d230ebc1fb4e8f85164262745c4d305aa19c435a4d259b9234924a5c21112953a1e28485930a493a162c98ed69cff1c7c38b4e7b9e7a3d1432e8f049cd339a461b8687181539a63418681181126964d2853513652d8620d8e1e94c72d8408a8a628e5300e439445518206154264ac05b1929399e3b781269ccb082c161823c9cc7159c7f84e618bb600d272fc61912f939763388ac69cb7112403b476d84261db2394c0dd0e52019a72cc1c506860b4c07d837b1fee14244b285249ba7094c6e94e578c360932523c049084a179c1e84a2f81f641f250bca17148e28bc1158a38948f08941138a46942f285c512822f1431395613c82a89ca71e5c3cf4e518846121c07184b519fe415440e853309cd393603f80f7035e406a39bc07f00b206cc39b8cfe8e8b0ebc25a87450ea241541f94e49809a111c03b4e47840224ac0ff4e458d0e17aa721c3031ee132fe3058cbe9c83064c0544de58416379271fc55302f138f6365852c9c6f1c7c2de41658e3e0592713c1a91c4b03cc8364e23836e41b2710c49507bd387e70f8427085a3d6a70fcf5108663d4a0ccc1990e11387683180949c33161427e4e098312037c04b4e0380c2017c3154d3f883234fa39ac579108a1dca1cfc39f202913ae39a84ea9bff099c7ae4dfd80c20174367852c9bf31b947f7830e9beb08447b44def857a416a6f6d073047d37ae1cb82fc9bcb09446974de3827606a40f44113822622824c2c9850b12047a6f0c6a90e29377e20686508d771aec1874ddd900641547df9057001a41b269fc4131a7d376e2e785f29a631b3c2944d1f9a62347a6ecc6510c9e173c2fb4d9b8586439a6c4cd891cfe061c6cd4d89831206046c44dd788d619d267dc31505863e5222ec3b508b9330e0d790129983330466a8cbd0306334a660ccc11986061c67d4cc1831206046604dc9802e001c6e44dd58e821ff41f94dcd9c3e025a492c8f50e3a1ba449286491b99374e12e8ed49ba3018402e85289b9b25744c2c52f12f12496492822b130924de11c89369b830c9483d4ceb80be017402d8dc119d6050c6e84dc180be016c09e813719ad33c609d8cf0826b04d409c813f1bad04d670081351c9136e680782429a6309446984db786b23d1a6d6c0f3202136ae06882fc9b430dc46cbc34f0751361600b83fa9b03173c3154d7b8e0a0aba6b8cfcf1aa3007c8154d2f856e3da2692c72b047d348e0d781b11fd5342636786d3043934161a8834699ff0ebc20883f299db082c65fc2c5047d31be8a8881c98bb012c03b4c538ff620324c9cfb9081525f626b840a92ef175c33e497585a20a7c17c4973893625a61de84728aa315447fb496586e232fa4b1cff52055256e1a9870892ab15140b34953835e3ef24a7c055036e42221e3c50b078e1b524a6c5531f19252e15e8242929306d4094493d88ca344249ac5b5023e3d8a42ecf4f209e0b6c2c4871f0db61b745d2893b126e1ac406d81bf0b7120d642e8834926724cc08a8111135524ce4ea810f148d24be02f82490056036a0c6c82f031924b61a7870892571c9c7e149218b8617aa48ec5090aae0f9c296491b8e0e1bfc8414917837e331a488c7070339235e2e788d6921f1744139867692170d6434b80a5055923ee1e983d9006902be02780ae91db022c0448ef291bf051c67a80cb005640ac0a380cd0116022446f864b0c3e1ad449d88f9131e264c11c88e79d9e3b9432e8eec91bf) (ReplayFast.packedGroup 6 0x13bc2cd83ff17c63224292814d029639642858d0903461134027917898633c8432386b51e020d044928c30995308e43064c898e3a3c04635c4d90e2d30c60b48353066d308638e8b0506a6370479086eb01432fbc6068c210da60c24185852900c210f41fe84391f9a12a404280a1006930861a99137228a0d2c1a3802505a60de45f180da981b052c0ce4be38b360ffc295483589de036a32fc8350cbd2e9e030910e972b0ffc35a4b258c623c82582c6d70e3a05841a986990e112a7e5b68b05044e2a7a591cb2316492d0e16c896284f71924790416184f605845b9871d0a5e3ca45b14b4185aa3afa596c50b0da92ca6268847690b73f942a5427b82c2216c13d88e48b570c8c377427b82c2216c13d83530b5605c456f45ab8e4a45845fd864909fe302c321835315be0dc482d816902da3c0478e85750b3604bc35a82cf05b20ea40e88b290b56139429989f88b5716ac6358b9519520c546444b298c9214bc5f1485b97de216a58ac04f0341216e0b0827b0e3a45847908bfb0c92190c6058b1510b62bee57d8b2c90b7216c2978bca90b72ca45a0885b0a5e2c725a0c52f17e9216e22c86f11112216c2e286630cbe1a6c780835b05163dfa594cb27044a2b7258acb41044a2be257dc22515cd09ee13d8b3495bf0dc47f149578ade300a454c4d108e905865f78160902f1bc442f416182c22dfc0b084918a622dca116c5cf045909ee1128aee82c309ec4ab81610922308a2e5d1210c4d12466108c0d17f60d4c43b8817106e140c57d88a915be3d9c22c8f7702b615d42d0848f092214642e58b3116522c52598c3030f852ca622c8ba70522198a56fcb29044a2b7a454cbfb18422bec2818c0d10ee20dc1a98c0518623ddc0ad85750b9622a257dcafb168505860b0853122d22caa0b0c27b12ae14c40b045cd8b9e17d20b0cc2f1802140c3798bfb06a621dc444883710b6300c22c8f771ece15d40ad91890b9a3b040b085cb1661173635c86dd0db6197c5cd869b0c8a08b6201862682c31bcc43b88370a063d9c03f815b1eee15d422c87f911121f2c1a9817f065e14e47a88ec1213a0c0c7b887c306421734116805702c142762e58b9a9d83171433187e104ca44aa5f2c54b163715d438b45cba3121914201862b0a4a1db476041618de63ddc4338f670366172c07a816092af255c5af4959a2fa15224abc27b065e05fc4ab85312321255e6198c1317f6300443b88370a6a42745058bdf17ca2c6c4ab895908b20c0c36e85031cd61f0c7bb8f7101ea045c11081b30b9605860b0902900313dce7b988698a0621a2618cc0516ca305c7b38c30a18f02ac0d04dfd803e00cc1ef4c138de61bc46094c0198021a0c3428b20980330043458b3284f709ec5f7c5931ddd09ee349918f07ae174c8b09193218e021413d85f706a61b442ea834522f21c3c6fe49fb97de27ea4f9c5310a6a14e44f9518f97da463c5af4dd98d2617e43498dd8a04b1a4c0509024a3271a4c01080a107b6431a454cc21173e30b45b288a91861463e8c791918a5e2fe28c7caf1044a2cda5f7c5330a6e2fba8c6cb9f0a5e2e328c5c3030dba0c728c4c6d10baa45128c3c5690ac6305a7e9c2e307012d962818c1696bf2d7c5b2852f16e92d7e7e9853516bd282e29a8b8893f7282c29789faa30b45dc1a25137810e00ac8a2427ba26e034413d91788ba7174c2fb518389a2134c8ad51818c6e2dea8bfc347069202248bb517d8aea416a8bdc08701120d228bcc35322ee00d40b69144a2ef0c2418580349fc70d240448fe2a2eb0dc41d34c218de61bc46104b958de61bc45ca50c7a18e12b27f1c72106e23f8c1a4917385aa1c528b8c6ff0e2945be1a287770da945b61de84749817302c3418685164d45ae61e86851689303660686830d0a2ca2606cb430d1630328b4c22515c1459e3428b34a2cb0b6431548d78d26235a8b0c6d90d26256a57dc22515f5457e3f68384a2bb07748a981909817302c3458b4088f30ef423c515b8e3a1c4a8abcc370d122d028a9c7870f163f7c37d91518d820c3a80ac56d20294536117822b151945262ed86d4a28f08ac54b4a7394e6305c2b38a7894e715842b68a72a28b0d2c1a382d30505450e3688344a2830894574513d8ae6288a89cd13916ce15cc52251398ad615b45205137a25e0a0a39cc7390dc90cf6340833d1241445616f911494db15c453651319f6e2482897c5d50bed29b62b1856914d92fee2b1856f0ad22fea896c02f050544ae180834a90af215c4025129803e1e92892c3790e2d447618186df0fc12d3636d8b4c9e0f17e42f983db1e0d211e1ad88468aab155436a511981aa07fa603c35302e2301a88ac1d10709442e2018524a1b71b6c86d4ed786a63b5a591c6811645301e2ac8b398d961c22592cb390d121a1c5924b3996721a2c6034b238d0a1a0c5914a678ade15a42b88a66a207077484850ef85be0aa2362c6c50a352ff6341868117f943ae36d86370225438e2638474a1b718cc37246bf8f8e1f2441486fb0d7e146a7f7cfef0a35198e3418662a19b0efc2678474a197112c0268450a18f11ec26384aea18700c423d50c186aa3cb285fc71d0e2d42e61648286a16f056c73950b382220c3a854c2df0709429e0f680daa14b1c8438950978de2171436d8871212d427e37a8d8ea13b14c429a8bea97db)) (q (ReplayFast.packedGroup 6 0x2de23fbc7f724562bca57fcaff169608945884aff8456089c57f522b8c662bda3fbc6370c7630d231acc390c6a30ea0f5c0df031238243fb81ea9187230c06d522984c601ba913c03d00d1258e16b8962a2bf095c8af403980720252912cce1050116ce0e283430b65488e2688968a443084c30d8248a43f15e4078854102f14876670875aa437185c36a5219862a049a90bc03900d1485606b84f8a2db131c8b64339860e0ce2909c1c702ed35fe040807f1afd3ff680f878e9c530aec7fe8e2887e335846a98d551ab20fc46ad50fd835243f40905211856a0bc2907c20b047d41060769040a3e7084c168902a85df47cc12680ff05dd483621f8f9690b3180467687a710b21902905ce4b07ea482600880171ed1476e34691daa40f11ac2ae52058b0a1562901c2d90499480625984e8a3ff13442394b378da6149a4e4c5390a6227224e7cb370a66273a41ec57902c6407c41e51fd8a1a14a28fdc49909f547e639186e8994b164c6524f358c16180479a4da79b4e132429251f784fa09c405051f58a3a338286ac05321a947ce7fa824aa3e3187426f51ef807603d40c080e502c6468c0344a4788fe291a8f6c1b71c4947ae2608cfea3d312d467f51e781120b4406d51e589760ed41f951e381ea069c0b151e18b4606b44d751df81f638fa8eec39507161c228edc5d10ced473e8e787ec96370d6c58d51d981ce01aa8ebc74700d147562eb8eae9fc322847f0818aa3a70d748e551d18986082c7e451cf8fae472a8e6c1151141472e1828338a3930c1c18e4f57882a3d5a7dbcfb71c89471e183835d06393a961a88ea4a1073abc13c91429d5f1a447574fbd8e4a420a714c2bb1f79389e0d88e28826704cc71351758e4245d2756c7271d59471634b904292431a044904c95839a32527d1c3511f45470e21e83b89b3b037c6ce51b78e3a46da8e0c6950ba946fe3798542a18b04dc8624cfb80ae33ea1d0c083074140fe02a903e9a47069c6915049857a41226eec0551bb93f263058fc9197d46f6213803f00d1457e3d1874700ce001c11f4ce380fe330a14cc6f70532338c8af51bb85ea036a8dcc5650ff146de38982db0e2d46d63598714a36734d438c51b1822a421a8d7cfe1210d46b638a82d5165e0d2408081789d973b2c372446588ca155a8d5c2cf09c546a61ba837301b5246e38f83730e2a0b3c48d5175869e45d28d3cc3d0d06303a8d2c04d00ed468e80f8742a31b0d5c0fd81a28a7714ec8c645d58baa17ca687c1bb1fed198e22c866299e300d40b6917e826b04d46788d0ea3430a2c1c0519f810e02241a5519581164652887c16f221d467616482cf0ced466e1648280a333070c07d812ea32f07147fb5195877a00d28c8d06d001a21224f4c53113d1463e1698286971319741354a0b878a11ca29dca0b0a762e228c4c4d5081545f619989b8971b05ac2ac4b89971214c45c65179807601a28b9c0f3035240428b4c1cd0a5543b602790ec963f2c7c2978b36a28f04ac286852c9a53451c6945161899613da470c98511c1455e3418bcca28f09741288d14a28b34dc78c82571dd534a676982531a513b5676a8ed304b634a24abc56912ad450636a80fd0a5144ae108809a985b2bc411c8c2ca21f14442ac4ed584b2098c68a402786b2174434882790cee009c0b88ed50e220d22013c5d10d2209e433b867b09a644ac239802701160d64887513786b20baa895d12b0ba21a4413c86772212242a898c58b0b6d443e35780db06f2443a895c6d91df71a447e2436d86da3bea887c1690691368e39381fb1b4542ce1678714a13b18ec54a4b0581420d4c2c48f4f023e0de41bb8d071609216e281856310b50fbe29483ef0a493f8e3198b7a9ee705c42ae4729852a1ca2582c71f160a07be2da85bd0b1a07ba78ec6390c762b52777c1f91ea5304e391858918263d3a760c3711e9d39862c08eee9a1334245a24e438e4e07ec2de4c139e3e3db485d85b890b7216c4444bef8e463fca5b8c7231e392cce1a9837902d20d1a597c37722e60d12582c4f101b5176636a85d91cc10586201844a81432c140b080a116e20584595d141165d02862988b0502c2028461c4b059d822fbc7b98c13160a2ccc5838b2b0d02170c2b18503161e1b747214b059ee62c127bbc0ef09d13dce2988ec09ecf1b443134ec181423b047a8d14716153b060508d09845e2dfa618cfe510d130862cd871295d718cc31d8aea905720ac28d4c1f90b61efa050c0a102c2309c0508b3501422c161178b7295c32b642b28ae0953f0c0c85949c782b6067229ed1570d0a1a0459d44ef8de244c2050c16106a62c140508adf02da05a4791812f153e13bc29e8533141d14f64e3822f0a79271e1178533138d13be79184ee936f089c4db4a9f86e2322478081710e3a0d4c37486470d6a2d04167834507521b4c0c98529087a10e47e684a8814305840508a9f1833306459d822515e53066117822b15292a7e2978b628a7b14f44e644ef96c614f44eb40d38de61bc460c40a1960a1c7436b895b0cfe13bc6e080a102b605c406983770e2e15d454f8afb8de61bc460f4a9f8ad221dc41b886915f50286790871d0dd60d4c05044ef96fa2c1438e86d712b619fc0b086f11842056c0b88dc101a60ddc38b85750ad23dcc54f40d39e42191c38e86eb010e0d4c1268c3101a6) (q (ReplayFast.packedGroup 6 0x3a44c0c0690e8240dc8b28cab071e0c9a4b2c6cb0a4e14a426a84fc926b1b5c1ce8326919316440f581590e7607e4365840d0a52149c26a863d029e2324626843109fa32e231ec6d90dae194465045918c7a1642464c6d90dae377a2c8c73b02b2052c0a48c47007607e465081eb02621b6436b85191bbe32844648c9d01d201a43a087fd19421b6436b85910ca1232664c8da7088642ba2c8d113193612d41fc85fb0c9507ae4c081eb0d9631a20f5c63d1e39056639d813103f21b6437e86d714c205640a9805d0a3216442cf85b903960c9c31e837d0a4624d45268c7b195e0f7423e88c903d6316249ac6fd0b7a16e4265840d1ec6259415982cb126a0b3c63d8c4d1966322c65d80e516bd16462c884910dae16445bf49658dfa1c1453283a88b23146439d8a6102a605640fc811513ea48c453181532462070c07d8705034618f436b8159064e017436c86c90dfa1b2c4b283a918e62cac2988b1f14fe14942c880db21e20acc167862f1896192c87684508b231b24381859109a213647fb8675014129fe2918a7e98e71b3438286cb23760a741a28ff70b22155c267852492cb070c36b832700ba1bf4365838d12ca149453f80f918e529fe36c8b2b0a6231dc53f8b1e98e71c143818cc705512cae8a68b2a92cb03ec4b24c4b98ea320c6588c4b195a039420f8b5f84a63b72531c0fb0c7a1b5c193805d0dfa16e45af85870b020db48cb49f58e7629840a9863d0dae0564193805d196e04546398a63045627d2639c6d70b3e14c4531822b1459232636c86fd0dae16f446484a10ca232ba5afc6fd0e0a1b5c19383a9025a04ac31e805d0db21b342dc85870b0246ec87b83451fee303450b4a658dfa16e42de84cb081a374477a82b3126a0b5c63d8c4d1966322c65d8c9701ca095c76e48558e7a215249ac6d90d921c1437e86d70c9624d41d490f1059e18ba49ac6d90d921b5c49a82d72025298639d813103f21bf4365851918e629946508caf029a3e1c63685bd197204cc0d490450f2241040bf8a6114f310ec2944a658e7614643658a4d0882111c8138c9894c31b5c5af811514ca29e429a8a6098e71b643658c7318f631d40a6804d220a14a2526c6d90dae194239dc73b03f214e45264c418806192a526c143028229347b685190dae3104196925c988307ec8c687a9188149766508c991c92311a39dc73b0dae285239dc5311412260439d8f1ca4b7441c8f24f1d9e9e413c0b28f5305b63c7483f525983f616e249ac6fd1dea0b6c49a4cb79e9e413c0b2837306ea41fa526c6d70a7204440878a4c94c304545304c79a20e01b263bcc79196e31da7c8c4b51f22479265bc5a30b5232da92bc4a11c5529fe21b843d195d298e36c86d714c629fa6e6c0e323ca12046e65255a0c6025a8b2c1b51c49444e65084391931408e07491bc8b1707cc2c585b889df1a042774ecb8dba3b2a6d3cf1d13021b2c6d380da963f1b5c5af86d9163e08bc614d02318512fa68118be89edb1b5c299811116e93c7636581c1222537464c086fd0b7216f42c58f628e771c14683873a97e714c429c8a08959f14c453b4a638db214c453a463d8d9a1c1431e49818d96374231ed19f021107e60fc89810a6a14e431e89c293eb2a8408a8a228c7b27d431886d90dae18f431a49f58db23c74567498183f21b5c57e463d8d921b2c20185290a4a189c315812d130107e636c86d703f218ec31e8f3b0222285231ec63b0c7a27d431886d90d921b5c36589970c6a100c29485250c4e18ac09684d905b2230a4fac6d717f107e636c86d703f214d461c41f98c621b6436486d70d9607e45f991650a5214940e592590c4e18ac4c0c4d905b2495a0fcc6d90e0a14c431b853913023db4291916513ea2fa453181f903463c140a94f6d9eda459620192589edb1b6437e89f517d23db453149818db22fc436585250a52072c31886c924aa132c4c0916524b31b6436b86349303017436c86c924ae036c3158980a4af017446152558db21bf422890cb0f4216f46134e2981de38a2929c6290c5e100c32852518d22175c33b4ca98dbe32a2927c1c120b549362eb86a90ced492e1ae8f5d0702099487752498ae21f0a7f5cfeb0abd491e8f9862ea48b0f142a7847aa48709d47e352418d52189a8b2d1650c4d455600f9154a47f00cc81551ab89b246aa91ec46b1db148ee2ce8716a47313642688d4ca46f1aa431451c98a12282a76dc2392391347e68f825304ba3b6a91ac0e704c648420f3c5a503cd067e383819e98a700cc0158025003e0d4c8c243d18762117c62983d0a45f012c05545558aaa0d2a5bcc69104f20d241a286d1020238fc33d4aa5a45e2a945bc45f98d2617e2919c08905aa41fa918c705033948be0c48b789afb06240c08d7c84830b0c1204edd89863b72916c1ab01da1d8a635cc6b0d6948ae16a8286a10b1b7c11c91c69e333d741ae90849cfb39f478c82511dd539f612f82551da539e639091a90e2d38ee2b8885e9b3318143058e3a9b0f361c0c381811b31361e6c381891cf937ce6f98d649c0f39e46ac4e0580423e5a6f8cdf1030638126f9ce07030637ca73ccde7030637ea6cacd631ab235946c1c4c304160ebc2088fc896f336540c08d82969710441d7821109863f22552c1871cf118d63fb863515f92a5e57a8aa5045e2a5a588c225044e) (ReplayFast.packedGroup 6 0x17ec197820909ba12d407685551ade0b048a6840d081e45546b1455586a2084c1538c4f0bf6085410b8e571ada32cc2aa8cbd2223359c130803d19e532ce10982a71ad212d402c82891ada112c6ab80ed22220d540d18cb3241b0e346af514da142373c3d64cb38426356c0408215041200bc6b08345229a0afc0bb90ab19663552888c213212a0a9a2d5c01f04260a9c7e78d5b222248346b48d5f029e05346ab8d530b5201540d490951aae03b46b6813106fa16ac0f4878d071a355c07680811ac20afc31a8625109244c625c8d6e8f2b00ac109801f1f2e11046b68217087617d45af8d8321e2358c024843f1ab60824918828904661e5483a9131037e06ec6b082691aa944c66b48d570b5244c457452318426007c7cb84411ada085c21d85f516be447c6c1cd5b1aba0a9c145825f151d00de6c18d59056e01644ec8d63075e357c0a78fa500f200dc224820b04a235a425a80ef23d239343ff88051aaa417c3cb9007047a0c546b08231071e3dbc6ad4d83915235bc16c861b0492007c91848a9a11a354c6c18d5d249222a26c1c9d91ac6130c67f8805200e360c16592609b073564162860b0416090c6af8315073a3bf46b048a99f9e39246b184c300b600846c18d5900f210342248cff1ad21ffc82a80ef20be207427484ed08fa344c2d08d6b0382134445491e724cb194c7f68d5a9b0709446c15263889201e2930c2fd24bf0e746af524181d201aa225c63107d21374920844b24bb01e4924c14f1abd490602692319f4a357a8b6c0ef09d945360d581b50362355c8a2cd531a363552894c5fb0495215e20d84c307f119062ff8d6316be104c7eb88570c81444e8948f96a20b09840365103876a0ec46b28d6321cf10ec3624df5810237d2857cf6f1aa9418604080831ab6359c2638cc6a027373c40e4fb98c16130c82a907307ea005c65f4f7b81de0b1412b8f6d88363b7278ec49522d93c3e07581ad0509327664e8d5b1bde1e9c3f486a10ca619746b38f078aa63f3264ec4d5039a016c663469f8166180412c8def0f4e1fa434f865d1e0e359a34fc601056e1a7a142c60104b20adc6f2808100fe003c6ad8d551f7208fc1a182d305121e9c14287e90ca61a821e5c60107963272783c1a5099e01846638d5b04220a2c7dc4ed5837206c46b585531aa9396e6a985231ad539666ab81ab1c7f3bd46b043cb8006003c1e54e338a46354a717cd5305ca439a70fc1c10aa638fc7fb870f12b537ce28f8d5e9bbf0dfc6b04dd1857617fc20c84b507f243744024dcfa0aa0fe26d3c1c91b4e04bc00e8417083e10746b48cbd1cb635b26d3cd5f029a352e20f8cbc8a3f147c6ab8107029603ec6aa81b12176358228fc1a7035a06ac6aa8d6b1ac2147c6278d4b12c635626a5c5231cb2356c6b29199029a32f420f81311a961c446b74d4b9b4e316c0048d4a9b4f130c10882531f9129fe53f82551ad929fe6c8844114fe35926c8cd3700f129fe4ec8d6301020b1402b860b09860ebc8468d571abe13840a68d6100f2103422483f514fe35a26c4c0211f4135ee16384b90816148c2fd8d6b037235063528755107e219269bc14d1abd2f4630583af09860fea118c20d051608c48508bb79e1e472a4fdc4391cbd27ce3788bb6936727cc4fd49a9935214c44d94aa58a622f420edcaa503b5296e28e8ff4827b04f40a181451b9d26ee1a889ba939f14c45ad8531022a296a4e4c9c9139d2ede37986f5176d347e18d8e2e9a27344c71984851ad1344e243847f1acd32ae199826e98df03a46378caa997312d42d4841709d932de010840a9967417c1344cb18352049a436c0dd10d932be23f8cab0cba32b640d880b08bd32ae23f9200993b0b1412d90f4993703a421884ed219201a2630c15918c11d5e3ab84e89933131444a4c978dae0c9c6504c8b8582332a641d0111bba31ee00a83f2949b293477582531a6d293612a82611a2926ee7e381c5068926760f985b883bf3b548a241d783ae26720ecc6d5067e19ea0ebc1d703be076450e41d79582075c511499d937a26ec0ee899c931f04040bb48d99a3e097c13082551a251f0e20d840f1a811b160268f968c7f045436287c28be310dc2f84387949a0e1c31f8631131e173c065802b205623624c7ca4d11f218dc4c7463f92be18fc5264c77822a492232fc67f11da232a31fc63f11f1152622c86830cbe152263ac69111d931ce34b8f7a92ef022c044897698db15b48814c698c62108470f4c59a0aa4792626c1871b21312e6c48df2988f032c06488a306f5310604280891ab60a2c6ae4b5f8bce358a595c18303c52c962fd83fa963f41541fa4a7f900e48b2532c089010e2982531c089010e0d441a44a61869e0d22526cb25133527d62eb924093031a4c7834965806600c418649358b9e491a490c2af0562418487b427586a20a74166834b038a036a0bac35102ea09d48c24175806a05d48bf48c98112022c30f473b84f20d4431ec0a9055d16462c9871283f30f3c49041eb8d9a1c140448085233e35ec45141598e7607e4365859103d605640ab8ca1088214a20acc159126a18f40f585910db21b5c3658c410a5118f60ac873b029e23242c8813103f21b5c6268c6d192e00ec073898083d7056439d81f90c7a053c5268c4d007607e439d81590b221b5c0f5863d119204c463689651972)))) (q (q (ReplayFast.packedGroup 6 0x356c04082c1112a0c640568cbc912b47cc6ad82c1010203548158217003e093434d81a501ae22547cb8795081a35942618c8301da35a42248626912b32f40e788951ada130c30e8d6498f3073c6b68cbd01ca35840d280d500a647cc1268d5b0c3a186c6b28d6f09864554837841f244d0a3e06b80d50c361de417e86b5049e0d5414741cf997a09840e78d6f197a03946b081a501ae03540298c4f007a480c81591f300ce17ec31282091ab61d048378ff51aca0afc8aa907519e613046b38d6b248a071c3298cab1aa9091e7ff8d54839f32f407281cf1aaa071c63c82611ad6131444a91f30102356a0e7cc79034a32f403f81cf1aca17fc261842104c21cc20e7c1d10236056c0e78c4f14b6091a63cc0d50582356c109902a8d3f01841c380db198e0b5c1668d5b1ab2357404082111c32039c34f8d2e8beb0b1425886a48bb717fc2108c7907f116ae62786250c3a35bc0568d6d1fea32f42d585211aa516ae01e82610426356c160808105ae00ac012831901b612c426a84c91ad635a40db843301d2435218cc1bf039a355c64c8d6a815b084c16b85db0056007c01b8fcf1f2e0c646b2861d080210ec6b6835f0bea2d7c0aa85ab015a360a18cc01f1f2e103401b8d571f9e084c6ad8d6f058202042ed85fb189e0fa426183f91aa2354c0a6862708923fd46b48f7d01da35ac0d683189aa304c401b8d5705ae046c0d48ddd01d6357417e838d02a933fe2fd90d6991732e44118772915311046b64865806e355c07684471ac632e4420c4b5103a415467f46419ac60ebc320444b801a048201bcd5f1f4a007c01b8d6d108235942258d691f0e2d7c0a7885923e63e5412585cd1b05210642c80371ada21046af814f04be3e546ae4841a11a00dc6b6885900b621046b581c1070e13548788d5d23ce44d2420cd53115221942fd88591aa235840da8c8b10821d546b48d41887e38147c24c8b90b2093c6ad88a91ade13144218d41099e322c6b34d4190b21e5412548a990b2135c3ca8f2a90cb35bc26288591aa235841638d53036a22a443284c91a8235a2432c4c510b235446b082c7006e35b41c3805b21e2479c3528865107e1d542be8d690b3e10fc7c3900d16be17e46c148a990b2035406b8795205521666ac80371ada22a46b7924900f23f3c206804d04aa2d7c42c48a99ab200dc6b688a91aba096486e8d65224644d66ad82a705162a5286ec0371ada09642258d691f0e358c1d7841d0c0a0adc105913491530b3c9304037a4ba35944548d6f21ba00dc8468d529aa3357c16b8d511f494976220925ca4f31034216840b0776358a891c4d700b6022448b82d51ac2036c6e382c30376354c6aa831512a61dc4803820b047a094486ecd5f1e7a35727cec2db1cbe135c01680da9c330e1c30286011aca448c6b74db98666059a203cd6f097203bc2fd82b301b2100c2038d5300aa06d40098d5905a2356c86e8cde802706d402a83151af6415c81e90730026090a6bdc00d001e36e2203c4071af50c662fd840d0806359402c831884db35bc06c84b90986131425f8d691aca35ac6b3840708063e742eb8e1904d93e762018fcd0b023e72907c253241d49de153828b04ba2a2a93ac2b524e70a2c1765271841a0af4129823ea4df04bc6a9526d9aae054c2d485231ad612dc0d6857c9a3706dc0d981ad1aa635546ab8d1b0aab155465e4fc9868615440e682d3189e0dec9128ce11df60a1a6c4c06109aa073466347978ca60a1a118c2c51f923594264823119da17ec3008f851b1235b2118c05b0f3e1e8c82f87971f7e049c8368315000a03dc3038d61010e071466380db1ab60b341188d5ca4d7005400b906d0ede08fa7e4cfc9058a182c2619101199e2f441fd8d671ac60eb424a9269809a0f7a880c803100a3efc803906d002608fa7e4c40d087e11146b28d63075e130c5e88fc91006004c88051c980b6354c0d492311f0e358c90c8449087e35b46b2852b04b22f446ae88031df2472290ccf871ac63e5c7c78d6504a22f446af8d5d100640148e4cfbf243235827c7c2511aba36446a98d5f00f2053c6ab81a9026209546b6820b00ae01346b180211cbe35bc1628f8f1ad240142838d610bf60c5473382429f1f354c0d48079026203b47c784230b5212e46b384cf19c635548c884e708fa25348e48526a323207440c904523213e3e259808301da11044ec80791f2e358c18d80211cbe35bc9338d5900ae0b146af814d1aa616a421181a91f1d499e220861d1f56102a918c01b01160e1c6b38d6d1f2e11246b4844118b23592910c05b01b5455604082bf20ad45360a58d5ea28b0adc15e8d5d21ee356a62cc41701da316440e8cb8a1c70acc15a82b70576356c6ac92211add395e15b84b500b203bc26c84d31ad6359c0418e571aae06b47fcd05720aa105c8f24e57810612d402c841723ca415482b81b7036645122aac4171aba03bc12e803d00d61d043fe85551ab23dec72b4555882e3574077825d007a01ac3a487bd0e821ff42aa85fb1966395e6b784d323ca359a659cd5d04ba03bc15d824f05da0a2c6ad4555a1b2359c26988571add0916122821504260a9c1a883451ff2084c1a882af0d221a5c10a8fc7048a00cc017805f034605e42aa8d6921c634444614555842a084c7e3802f06a20abc0d181791aae1a5434b82891ab6) (ReplayFast.packedGroup 6 0x5cc65e8449015a356443c8d6b039e07cc03f800d1aaa070c0e28d531ac2079418a887290f321e40e58d5290f3071c6aa81cd1ac202b46ac8315214621ce3b78872839f13040e78d6490e735840568d5902e632f4105844901aa399412182510bf6357c03c8d5d1bd60bf47de864e83e705cc65e8449015a356402b81a5222e3efc6c881f31aa51eae0a6807883e705cc65e80371aae02b46ac81e50c0e071467d8d6083cb069483641cf898a12f46b787ab1acd05ce0b98d61038a06fc6ab80e5039a35ac0e48d530c0e26e40568d59199a388a0b9c1731ada02b46ac81a501aa0b0c0e78d530386072c0de8d551ad6355c03f80e5063207946ae81f310e61e344f14873815a356402b81a510f221246b384c5098235bc6b2843d0f570efc72f41f386fa0bf20f2c319039e354c0de8d5701ca072c6b580ad1ab2069412b837f13c6073c6a981bd1aae03940e18d5500fe072c6b580ad1ab20b0c02b81a50f1e1e3482f8849154e13046b787ab1ac9073e18c80ad1ab20c540d28127015a356418a82c3034a03543b887e7200e073c12b8d5d05fa0df41b441cf815a356418a8e6482e702b46ac825b02e603946ab81bd037606fc6a98d551ac20c5418c81cf03ca1dc47df8007200e1d1c0f985fb048105ce43980ad1ab2096c0d281731aca1814210920b058635844dc819b156f402c0374173863205ca4dcc1bf0392355c09c8d5282e705cc6b3808310e61fd60568d5904b626e46b5843500de1d0483790370fea066c6b04173815a356412d8873034a05cc20684371ac600fc2168d6f144e0af415b8d5b1aba19c42018d34944f0c640568d5900ae0694817807f1aaa070c0e28a26885b096c16283ca82e70efc0568d5904b626e431880d701aa313c1f385fb156e358c01f842d00d61d048108def1ab62ae47e68ac70a1205cc63ccce1050d2ae62eb86710c512ade06b8ab490e702b46ac825b01ae02dc4dc8d6b097a359c439840d085a358c55ac49509f121ce5538d6f016e26e46b584c11aca21cc3a0831900dd26e60568d59034a072c0e681c11aa626e46b04aa7816e03140568d59034a13146b581cb039a289e7178d6094370c546b04873a06e41d405b80ad1ab206944398d610f5635ac0e581c11aa626e66cd8d5690e706fc0e481c51aae354c30388728f5702dc06280ad1ab2069406b8575097a359c1df8e2f038635545638e5d0ca6356c1088caa8b5703ac07382479aae00dc65e419b834a07240e2819b1aa507ce033806d01d210b42108d691ac63e246b241cf837a06ec6a987ab1aa906160df81c9038a355c1238d52815b02b40c28cbc815b0c6401e80ad037a355c07281c31aaa07246b085ab01aa019c3a0874920ea1ef481591f30412356c747826921a63572056c5ab1aa6073c6b78185197a0c6405681f28ec3187412441cf81aa073c81547379aa60ede01b83138276355a0e7c185062632f46a981d10272054c0e743138426356c10a85ab1aae06ec0df8d55069a35846af83331e7a0a4e6ad8d5d054e0a2c54441f381aa40ac6ab81bf1ac206ec6aa85ab01ae035406780c918a208541098d5b069a0ccc4dc81f3214e07c455c8a1b156a15b40c8878b0f121bec3f88293151242a4153419b8c0e41b20c2c0371aae16ac0d280d701aa3144126902b23e617ec00f8209042a1e546ad8fcf1f2e3594098840d025a354c39b81cd038e35846aa819b0c0e0d34199906d154e286c3b58773030a165482f8807156e09a41fb850305260edc18947378b560354815801f1f9e035c3ca812d0a5516ae06a85ab1aa61d8439b902b003e26f669b8fce8ec3035409883191ae232f22d5c0d52056007c2d581311f9e0c6465e45aba3e6356c04080d52056007c12680550e6e00dc7cb8d57081a1d84312843f0b5635bc6b48d61058212e407685a91b8648b23b0c0d52056007c39b8f97081a00dc6ab91f31ab6020412685fb034a35943b0861b1ada097c6af8d5d137a35a407684b507f2320c40182bf1f7e358483681c50c0d26f606a902b003e09347cb840d23e6356c04082090bf6015406b8f871ac60bf488f83af00923a441c683970ffe0abc39686970c0e13ec0e38e7e8ec3359406a902b003e1cdc7cb91f31ab6020410b824d034a35bc26182c10c4e103401b8d57089235a40768c828e6f035412687371ada32f402981a50bf6186c30e8d6f1aca130c4de8d530392070c0de8d611aaa355c163807f01ca1d824deccbd01aa09746ae82fd197a357c12e8d5d073a0e3463c8d568e6f098465e428f9d22358a0ebc1c922d1073e65e81a5007a075c0e78d61037e07240e28d571aa6181c072904a839f32f40eb82131ab608541ad81cf1aae06ec6aa834d22f9073e1098d5b06b632f40eb803d01ca019c3a487bd1d1e357439b828f1ad635b40e581cf1aa51cde2d18f4f1379075e130825d1ada0a3c6ae41d581aa04c418c8cbd1f9e007c0ea902b1ab1075618c8cbd006e355c09d8d530386355403f819b02623f3c02681a50586082c39b8d6d16be09540eb8f6903aa28942e68a2683af0c6465e8131006e355c09d8d530386355416187371ada09540cd80790aea035c06780c90c0a359421f85b71cf2075a44ac83f10051cde0a28cbd026239246b18079088211246b28d6901da1cda18cc2e5028a06f46ab40ad8d36035481591f3049a)) (q (ReplayFast.packedGroup 6 0x16a48b684b90fea35ba3fdc12109ba359c68984b309cd1fd626e84d700c20b7c3fd84410c32137c6b187f50112022c62082a70952344c48147f583a239643fa47fb9ada097c1c380611c7e16a4090837f11161eec3c98de31c651fd665e825d028a3bd46ef8c8e8ed3135c00682cf2442006c1c380751ad91d7609d8057010606b425b85a90242003415b90190ec6330c808817f108a487c6aa442f8a8215e21d1cd590416359465f87a7100e2f443628d62839f00dc6ab844900f204c40e48d6b035a003402d92310c8235bc2628f9713b2358c2fd875d1ab2082c16281cf1aca3e047c7859f047e0e8c3d141cf806e355c09881c91ad606b42178d91039d10be2178cbe8ebb11248894641859e41fa225c0e5028a01a21e0c037197a356412983c0885f414c5e843c18d3635642fd8d5f1f26196c164828924a2356c4358b4b0cba358c78e8d66866b0cd40dc8d6106d3483477e433589860b04040833506d2182c118436981020b04261805902421d7219ac05902421d8c4038cfe863312d426881f31ace4364402884323e6356c16082478cba1a9a11dcd5b041208de1608b8883e717ec0f982319d4235620f9c1f3197a17ec25a812100b200343058d6f09b20b3c35a87110ca6358409c90f701b6356c04382110136355209cc2c300ba354c0da83151abe3cf46d58d5706fa04e41b487e30fca4114225911683e7003401b8d57246231646b384d121e248846ac82cf0c1635ba0e4c4cb024e359401b8d5700b600340e48d6d070e107406d81f31aba03ac118871105b20b546b08d591ab606ac1bf82550c0a37bc3d18793066a07a2118cd5d1ada35946b78f8704be19020f9c05b099600346b6838701b6359487882cf1ab23664316825515a1072626581271aca00dc6ab805b001a07246ae90f713b2356c9188d6301b643c477c83af08220b3c6ac8d611ade06ac8e88a7f039f48646a941c99f0e132c0938d6500b600346b183af0822073c6b3808b01b6357c87180371aae03ac16f87ab1aa606a40ea84c31ade0b6416a8d591ab60a9c12881c883ab37741f941cf824e35946b1841121c600dc6ab80eb010612ec6af87ab1aa606a464141c985162a2a0c2c02100e9049e70284d5006e355c8c485231aa6049c6ac86250c3a35bc6b68387033605cc0c28d6882e712e40b9419b801a066a0c2cd6d070e016c0068f8723ce43c42e68b5f1b0505ce0d48055024216a4217919109d9049e26a85231aa614748c485fb001a313c0938d6902e604840c28d6d0c323d846b782c519c6004c6aa8d771ac106160b981271ad2135401b8d57001a0e1c12a818503370acc9104185a31217ec2918d53035204b46b081211bea36246ad4173824e35a401b8d570a46354c0d491890bf612e46b78e5f1ada095409687111ac104b618a8e670481049e01b8d5709aa148c6a981a9231217ec02d800d019235bc72f87111ada35841c3831501b6049c16a87711ab6401c4a540c9806e355c6a981a9239208c2006c12d197a003420680c91ad21b142118d62825b003406484311ad102b68de8d62801b02b46ac80c91ad2003425b8d6b039a35840e58d53062a07046ab81c70c0e04842d4813b039e43f2006c0c91ad206940968d57001a35840e481c5039a354c3038d6b027641b43b98823111900360648d69024200340b9812d1aae02b46ac8057034a0b0c88b8793030a354c0e58d6b0b4a073c0cd81e8839f03541be837f05fa35720cdc1cb03aa35aa0c2c0ad1ab203246b481210586004a0b9c0c91ad204840568d5900fe02e46aa81c3038a354c0098d60825b03246b48121015a35640d28859037a06ec0df8cbd1aa635543038d6100fe0b0c18a8319207d048607480ed048d033e01b8d56801b17ec0678d65019235a40568d59001a32f401b8d570242110421d8d6d1ac618042d48d6f02e6033c6b280c91ad202b46ac8057034a04b40c29117109220fc40c84e708fa3e342a085950af235aa0c2c0cf1aca0efc0568d5905860af46b08d5b038a073472e412d819235a46b38d130762139c40e87fb148d048601b8d57019e35940648d69015a356406b840b07ce00841dd83c11ace12a403b8083063604c40968d5319f635840e281cd1aaa157c6b5854517b9003600680ad1ab20b0c11d82371ac226e455b8184801b17ec0678d65015a356406b8319001a358c26f8d6d04b61fd40018a26801b0c640648d69015a356402b81a5007e46f45138741047240dc424807f001a355409081c31aa505ce04080831ab63a2c6b340cf819235a425a80cf1aa6070c6aa807f034a02b46ac8057037a355c07681c91ac20b0c88b883f03961d546b540cf819235a425a80ad1ab2033c6ab8859037606fc65e8d551ac203a444240cf819235a40768c8b033503260568d59039e35b412a8173197a00dc6ab80c90ee6033c6a9819b827602b46ac8cb10336286a067c173197a357c0f981cf1ada02b46ac81c9029a35847e782c304160084067823e83e71e9c064c8070192073c6b68173197a02b46ac840d087e11146b28d630c0a3a42067c5fb0c0a3e146b240c982e632f47cb8021003a073c6b68f8716be033c064921513022bca0e7c173197a00dc6ab80ad1ab2313c0f98d5d056e03ac0e741f38892035c06a82f905fa13f43b49214839f05cc65e8449039e07960988078839f) (q (ReplayFast.packedGroup 6 0x35b426f8d6286d31e0402b85ab06620c4407d8d5500fe02f484487bd200e0da46b083e1197a00dc4458d5687c30cc402b80fb1aaa01fc05e90570a46359420f8fb886d30b4c6ad8211197e2252198c31101b203ec6aa80bd004600a405981b3034e06c46b58d571ac23bd401b8f6b05ae35bc65e8d5d1ab2095c2918d65083e3b72188c0290046003406d83111ac203146ac80fb01fa0da419883e104a235746af8dcb071a3f1c17b43e1818a35641b483311ab60c446b080fb1aaa03fc1f68d6509aa133c26b8d6b0abe359c6b781b30a8a19741f08ae487db0fb46b480c51ab20da41988d5b0962015c07d8d5500fe02f42318d6f09b2134c6b58d6703663fe2231c211096203ec6aa80bd197e182c3d38df5100e06cc2df8d6b076a13446b343ed86d20cc46ad84b1062235840628d5901f6355405e80290992048c2658d651ade35ac30581b31be90da61888d61018a356407d8d5501fe04843cb8d691ade132426584c71aca35ac2af8d670c1615141b48463197a039c0728d5d1aae107c1e08be7025613cc1f644639aaa04846b484c71ace132c6b58545099235bc01b8d5701d6357423181cf0c59118e6ac81211ad213246b2860b15c50da612883691ab90cc66f984b1062235840628d5900ae03ec6aa807f017a445c84490570ec640a4803905510220cc46b78463099e131c6b28d690c1616fc00b8cbf04a2357490682fc8b7f12c420b83f488c703ec6aa807f017a12c40628d5900ae445c814876310220cc46b7905720aa0c446b080f1005e359c1f08287065e25546b584d51aca182c1da8da707e90f866b38d6f096201fc05e80570ec6204482b906f2112210c3298f0b07c215146b584d51aca182c35043e1896200c400e846308c20ed41d8847d1aca358c1f0840d087610e465e8d6d145e096c0374331896203c401784d709b2134c6b28d6b1ace15144aa83b50c2d0c460628d5900ae03ec6aa807f01fa02f4078802f06b606c43988797151640a418884b109ae136426987631aca35ac6b388110a8a25541da83330f5e118a188ca8b20521cc43cb80fb1aaa0d6c0628d5901fe03f4014802f189e0c442fd83310c2635946b6831714b606c405e80f1006208441998df51bde059c25d879f0a82359c82f847b0ca609ba18bc00d04b6488465e4311951640a4398879701f635540d8835b018a356407f80fd01e200c40178835156e0c446b38aa705063ecc6ad85411b710c4601887310f2e03ec6aa807f017a06c40628d5900ae03f407f8835211242c454587e520520d6c078802f189e19bc1418d5b04220ccc71382690daa026c0b38317062216fc34291be8cdf015c62786530daa19bc5234ab78e621e5c07d8d55018a356401880fd01fe20d4545902906b603c40178c4f1ad62adc6b389550666296e6ad8a5b05052ade6aa8aa70ab211ea553c0570ca619c4523d12b1ab520d662788351ad612f46b38a470da920d662785231aca20d425d8d6695171cc43cb80fb1aaa06c40628d5900ae01fc05e80230052003488b84b101b522562918d64906b1ad433686d48f2f008c014800d0242036c2668d688e6303ec6aa80c51ab2008c014800d1ade1cc409080db1ad2132426584c71aca35ac6b385450f2d1ebe32982831ab51e5e66788950afd1cc66b780fb1aaa06c40628d5900ae01fc05e87310f02445c82b883f20aa04ac3cb8d6517a2316c6b1840d234a352a3cbc0fb1aaa06c40188023005200342918d6b0afe1d542a085451ad2359c28388351f191cc66b780fb1aaa06c41ad80c51ab2015c03f80ff01fa02f40788031005e313c36a85d70506356c10883330e6209bc32e8d670f02445c81481670a823ecc38d478181fa03ec26284c31ad63f446b2473180fe02f407887af20be40a48558167098612fc2a08d651f9a359a141c2871a0a0a0a310c6230da9185e231832f0f2d033e62780c11ade130c2fd807f0daa185c6b684211be61cc205ec0bd05660316017902a8183188436a40bd801a00a415980bd0046036a05ecd59058a35bc2698d6709ae35941da84d91ad6008c5458d69057a356c1618d61018a030405e80b9056603c401786ad050e0cbc1a18d55041615144aa877b0f021cbc422803d0af632f42d280ce95170b146b7800d099a451252dc66f0da9291e269866d158d28be09881451abe42ec6ab4a27881a168425b882322d926e60db81b30372354c6aa8d61137204c451749b9807e20662d084b719351d7e02985a1096e04844248819111e1fec23e8f8d0a821d7a10bcc4f14b635ac10b85a11ade084c6ad8033003e26e420591f1081a358c50d8da90a123fd250dc4b909ba359c68987fb0cba0ec465649b99ade356c26783ff1ace19f432e89b913c73e5c65e49b98b4210c48278bea8beb1804162825b047e1e9c3f485f49303192c31a8d6c920712e426184bf1ad235946b3808b10e9221625c82c720ad21e602b8d5b01021d044248d5f10e735840da851f1aa521ae12b91d8908335942068841111911366b18d65075e12d402c808b081a048400684d110d635bc4398d57089a016c91090f121ee0b346ac8d5b1ac2182c0d58b1f22a9113626e844c90e7137401b844c90d7134426e800d059e48842264859908a201c6b187f523d235923fac40d0b5204843fa8d6b096e06b4273847d085f10bc7c647f5881a) (ReplayFast.packedGroup 6 0x3160018403018a0194093850d0a4d033e09280cf1ac10496001807100ca354c01783151ab218948f9826d2055033e2588003004600a400680db198e0b6c13640c580ca1cda056cd61198e356a001c0651aa603c401880ad081603146b4843f197a0b9400180c3016e41b48058292800700c4056840b018a35a421f8cbd086e358c01f806505ca10f46b6840d1aa603c40118029001a033c6b581b720da000c7df80e70e8e036c6ae806d0596096c6ac40cf818a35a4056807100ca354c0118029001a033c6ae8ef91ac243c418a8d58819f00c4056840b018a35a421f8cbd087a35b40328d53004600a400685ab04c6000c0da8d611dea1a7c6b740c5806202b4205840d00ca354c05e80230052137409080c51ad6049465e82e5019e030c0d481b5035e355c6b08d551ed635747e48d5b025210e46b191bd0e96208c274847d129a344a0b3c03f024231bc2748d6708fa2532094ccbd024210346288d6d2452098c3a4874b0f7a208c91a82ed09da13a434585a72121033e01880ad00ca049465e82e50242102c2068d5301e241b40018fbf09721d1c6b780cf237a01bc6ac8d6304b627ec6b64125806202b4205840d00ca354c05e80f1006e110421d83b71aae35b46b181a90b5205cc8368d6f0ee61da441188451aba1fd43fd40c5824200c4056840b081a01946a98055017a06dc25b8003197a00dc1db8d5723222232001c031015a102c20680651aa602f407880c520da40447df800323ad031603282e4815b01946a980bd01e212c426a84cf099235ac6b38d69036e020c09090111aa60edc1728cbc80e301946a980bd01e201c425884d5099e13246b58d671ad206dc0418121207901c600e80ad13c601c46ae85ab006202b420585fb00ca02f417281251f7e1d1c8af8d590c3a35b421a922880e301c46b48031015a102c0118029001a031443a864121ee09b2038c031015a102c2fd80651aa602f409081291ad6091c65e8167024a0b942188d5d0ee23efc03890070e8e356403480070485091e01b8313024d059e03280bd024a1dc47df82e5200e10c43a38311048e3562094c121006202b420585fb0a1a01946a980bd01e2313c0db84b7207a01fc6bd8d551ab2040431040ad80ca10340948fbf0e8e059c65e80ad1ab201c46ae85ab052635a417283118b5646f49148d6323e235b2149c43d086e0b946b690bd1ac5033e01784b9019d01c6017800d018a0b2c03840ad82ce32f40948fbf0e8e1dc4803840d017a091c0568d5d016e03120b3c1290ee6208c2068037087e10ec6ab8d691ac616a43fd88591aba03143b49130815b103403280bd02ce096c6b6843d08720b940568d6882cf059c035424784ae21ac0b3c007047904a60328d53025206a46ab8037197a04960328d5301e20b94092412980ca354c0788128818b01946a98055017a03c40188293059e0b2c16682c91ade35646b08d5b036a02047ec9057024235a4062843d1ada18044a59007087e1dc465e82e51381031620585fb12921dbc4a5409b813635740b380c51ab101c648180711add031616580c482cf01946a98315036a02f40788fd90fc60daa067cf2b1add026e04d8d550206040462780cf1ab218841a640cf80ca354c0da80bd01e2084418a8fd90f5a1f8c850836505c61ec43d18fbf1291026e0328d53036a0d6c132805501e200c40ad80cf02ce15041238d5904220cc46b38fcd0ca60fc404d825704b20c4465e8d6d0882397a198c0f100ca354c0da80cf02ce02f40408541048e356418a8211207a254c22d8ca6848f02f40328d53036a0154132815b0662337c421802f1e5635bc1a685fb0c4636a41238d66869b00bc1254331805e3cac188cd6f098a12fc6b58d671b521b447e840cf80ca354c0da82650102015405e80310ef640a483791170962033c6ac831105b235bc25c8d690662102c7c48f85087a358c65e8d791ad90cc616c826c862312c4149c0230052003406d40cf8efe1f9c858877b20e6084418a8269047a0b8c3db4065862201946b782d91ab20b546ad801d059e357406780fb1aaa0b6c6b0833301fa0d3414940cf84ae26f465e406586620c4407d8d5500fe03fc07e80bd189e033c6ae82c90596356c6ac83690f3e01942fd8def14fe32f412d8d6d07823eec6b243c19ab2015c26190ab024203946b483c11aad01961b4879f0622033c6ae82cb1ab2015c07d8d55059a35841648d5b0666084407e834d066201fc05e8781215610b46b2860b197e29fc6af8cbd01ca01946ab814b13d510b618880cf1aba03ec16680fd0d363f4438d436981f6355418880cf1aba0b346b082c91ab60ccc1658d5904220cc406c80bd01e200c482f901f04de059c329865d0a8211ec6b340cf81fe03f40178c4f06d235640678d650c42092a067c3691ab216ac2168cbd005e03f407f846301f6355407e80ff017a00bc067824a88c7313c1318d6d2436092a216c01d13790da612885ab06620c4406c80fb1aaa01fc05e803106d235ac262842d197a118c6b285bf0bf61804454840a8b7f00dc6ab80570b5642243de8df51ab60b4c2afc88b1ac1118e2d5860b1bc910b6198805701f6355403f80bd20ae41548449007085a35943058d85197d10b619880fb1aaa01fc05e831101b203fc07e8031189e0f841f6c40d1ec210d46b643e1a1ea435421685fb007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x355203ac0111ada00dc6ab80c91aba16ac093888b00ea35846a98285097235a421f8246824f1ee48398cec819300446b683870336016c00690f72442356c1668d6101920c546af83691aa503266f787a30fca1e7c4058003001a22441b58d55065e3fdc2a085531ace12fc881888680eb00dc6ab8003111635846af814d20f900460938d6f0022359422081851cbd00460648d5d21c601d46b48121006e355c1d18d53096a06a409d8417039e004464141278192357487180751ad2048401b8d570746354c0d480550972049c6b2813b232232e20e7c13b082e0d92093c0751ad212e434d80c91aba438c09083a31aa611040938d59039e0204041807f1ab6359c6aa83e70bf6004c6b08d8900e1073e22083a31aa6073c1238d6a839f01d46b4812109720e8c6a980550192357487180371aae06a43b188450d36049c6ac85a509d611f40e7842f1acd073e0648d5d00ea35a41d18d53006e1d746ab412780ea35a430e82170495032601b8d572462049c0648d6e824f01d46b480371aae00343b483b71aca31646b340c993b2358c01b8d57246201d46b481cf1f2e079401085a9084603246b2812724ce16dc1e040c980ea35a421184b9024200dc6ab83a31aa606a41f48c59075e0754064852a839f27646b180751ad200dc6ab84411aca210462c8d6b089a359a064cd6709a2066a03ac3a3089207940e480c91aba01d429540c9839e18c405e8d6f074611240f28f970042499c06441cfa1c616ac31880bd1ade11241d18d53006e355c0f281c91ad613140d48d651f42007c0268ddd1ac62f441d78d5922520fea03ac4c90892073c65b807487832b347c78d58876f134c16792208747357c1b4c003001a0534097417782ee35521b2c1a903a90d3601b8d57096a13646b584170b4a45b218bcd651ab20c5c6b78f7b1ba232f46b6886507450cc6098812e862f0b7c72b855484270b7c6b784d31ace13646b58417076a020c02c81210962084c6ad82b51a364072047cd5d0b56135c2678d6f1ace09241098d5b04be023a189c2170ec1059e12b85ab00060034837806f026204bc17240638b5613b2005cd63007e10c426e825700c631bc6b3800b08a60f9a005c74b10461d0481b843104ae0adc2d58003189e133c1f384df1ac621645138d571ad6148c28e8d5305ca0c446b081670f3a41b46af800b0c0e1b5478386691c3d059e06181af02ce3552188cd53036a38ba178c41f085635946b184c909bd03260648d58851f17442fb4173807a0aec2d58edd00d635643a0805f20ea003415d8fed1dba356c8f38d58817b13346b6800d062235b46af81731aba0bc418b8cbd056e015c1478d570b5613340068145062601bc3a387490f261ef405e84431ac600fc198888b1ac20d9406d834d010e069c6aa436580ba054c44e434d899a003406d9061013640ba198c2db0abd02f62d584cd001a13f447188e10b3e036c16d8d61035602f218bcfa1089201e401087ab0262397c0e4852a85e3133400682f104a23562147c4cd001a00dc65e828f04ae0c466ac82f185b2186c497428f8b56133414783171ab61d0483a83111ab20b641784317806e32f42668003062601bc08382e4862710ac20f8d631aca186426f4311800600348108def0f6217ec0838d53062a358416d838f0d6a194c824428f806e32f4266800d01120b549198dc700c226146b282e500de441c8f28d671d1619c42fd8f1d051d0bc6006805f0c36479c93286b484870eec4fd41739ada133462782cf02e6090c27c82939abe0bf41cf869705f1090e30d8d59039e32f42fd840d0886358c01f8d5f1e7a40146ab8d6108960b0c3a09021241d05ce1678c4f1a6a0bf477d82f880570b946a98387024235a40068063024a21d46b28421016e02cc05a802b1ad64434265805f1ab20c5c302926b22020fd2015c2e51aa60e1c0908d69001a018c09288751aca108405b817300560fe402f86051ab105ce2108803100e3efc3a58e23000a4412096d25f1aad049665e80e51aae04948a681298006003409741259aa60b942d58d5d059635641668d6104b60b3c6b78601016604b2015c00d024235a41c385ab1aba19046b7887501b6359426380cf076a359a011c69b001a0b5c0118d5b024a359430e82490056085c43a8d68804712fc12787fd0bf618740118d64824b41d432e8fed097e0ed43fe8d5d164a3a82081cff71aa9033e2108fd6818b168c05ec37f03d1026e001802b003600b404583871ace35b425d8d650c3210f44c94071a14a3dba032c60b04a200a6725920907f5000e032800323f9008e1da83fa8007031465e80030bf601c40328d53017a00c40118029189e026c6ac83151ac2357c06780b3036e06a40d7811d1ad6355c6aa84d5071e04040818f6f1ed6356c6ae821104ae08fc810874107da01ba067c09b1ab2031465e8253006200a4011801d00ca354c03883151ac202f400185fb019e031465e8125001a357c0948d5d071a0dec8bb88751ad204846fa8d5b1ede419a094c0bd0b56033c00185fb018a32f412b8df51ab601946a98071062a35846f2812900fe0df485741298b563794178800f1bda1ee2092c2cd05a635746ad85ab04ae37d204dc0c5197a033c001807100ca354c02a802f0c3a1e948f9902b1ada35746ad82d70b56098c6b081b50136337c1ae87bd2421) (ReplayFast.packedGroup 6 0x35bc65f8d59024e359c2688d6b066a356c4ba82fd02530e7c6af41278962359402b8011197a033c6b4841b024237243958d6f197e356422a831909b5033e0158057096203646b68011197a02f42638d6f05f2359c01e828905fa049c6ac8ced1ca6033a093c3b507f61ffc82f87a523e608ea067c3b5051233b410591d10f3e08cc206905f0bc6194411b90c1053e356a03ac41b248100de01b8d6080af015c6ac85fb005635b403a91091ade182c6b280cf07ce049c6b491c31f12321c17f412780ea406c0158d6d00ea44246b780571ab2182c6b285fb019e0f9c6b38011197a356c0688d6309be049606c82fc81a3197426e84bf007e109c68983d10bc61932067c40d00ae35640158d6d00ea44246b782c5001a018421e84391ad2358c06790f701a2356c6b5808102490346006806121ee356c0088cbd007e35a409080571ab212e4068808b01b6148c16682e510f201a2068cd69097204840088cbd001a359c6898a1b076219742cf85a908be355c406820520de04c48de40cf89aa133c6b58d670106049203ac0571ab217ec0158d6d002232f403a877905f235bc06c82b3059a0b243058d5b1aca137c6b1803f019e193420583e7075a359c0688d6923861a4c25640d1897e004465e8121084e32ba067c02b1ada004465e840d087a35a409084b910f20246225812c80eb015c6ac802b1ada004465e8053001a0bd40488d69024201d40678d6500c210e46b1803f01a2356c04082bd042204946b584d501b6021c0458d551ace148c25983b11c9a354a092c4391ac610340088cbd13721d7a068c061001a0ffc87b40cf80ea00ac02b8d5905ea02446b485fb03e60344067898081a335a42068289002232f42f180c880eb00ac02b8d5905ea02446b485fb1ada193c03a8d6503e6033e90690be8193094c105803d248208cc3cd874880eb00ac6b685fb0c9e003403a84d50192135c6b740c98d36456a03ac06100ea036a048c5fb1ada003405e8d6f0c1635942648875087a01d6016840a80af17ec750402b805617ec118802b070e003430086051ade35941678ba68057357c02b802b01a242b2015c011197a017c6ac825b00ba00ac6b082c30621015e0088cbd04c2015c6b78387002232f400680911ab201d487b80db1ab604946f790210e82032400884351979024609380571ade0e1c0088cbd0006003487884091aca10840948d69098e359c1da80cf100e1d2c01e809100da0cc4015412982420242093c127046102460088cbd084200f42588090824f015c6b78387002232f400682c500ea43dc06d8d5b024a37bc8108741024e3594261805a824f004465e9279002232f4064c06f026204a41724075802232f410585f480b710846924057870e004465e800d0c820b3c6b480db0242135c26991111ac900de1c88d56802300dc2fd801103923572008c0370bf6015c6b280751ade00446b6838700b600340648d69099a3e1c06d8d6305b20b5420983af1ab2356c12c8f551bdd032601b85fb00ae359403a8d6f002235b41c3805b001a12d420c80c905b2036c269834d1ace20741da8b1e806f015c6b280111ada049c6ac860500ea35bc1c380371aae016c00680c903363572064cd5900ae01d46b780111ada0e1c02d800d04b2032406d84cd062e35a2064c0111ada096402b8d650c0a01d46b780371aae0b5416d8d5b1ac203246f741c980ae359403a8d6f002235b41c380371aae016c006819b8c820b3c1db82fd1ad2036c6b3837d024212d420c84d9076a35ac1fa81ad0b4a200c82a8793103a07a42738131063606160268fce824f01d49018d6e80af01d46b787691aba135c0088d6d070e00dc6ab805b001a036c15982d905aa0b6c6ac8d5b1ac2096410880570bf608fc064d0730f72222a02bc0371aae01d46b782db1ac206ac16a8d5b01021da46ae80111ada0b646ac825900ae0acc2d58d411ad2222c3dc87b520e621243d884b7062a396a03ac0111ada01d42fd85ff1aca35046b484b9024218046ac824f1ab60b041c380371aae0034064840d0876358c2d484ed1436208426787bd21e2357412f927281933e5c7d58cb680eb00446b68075019235a47c381271ab209546ca4127824e093c6ad80111ada3a846ae82a704be0a2c54841278d36004403a862d019235a47c385cd23e600446b680c91ad23e1c5af80751aca130c6b18413075e0fd43ff905f070e00346ad8d83041a43c416584c71ace0be41448236819301d46b280111ada106409084c3006e355c8098cb880eb00446b680750992133c6b48d67019210043628d6309520c6c2e68b5f084a2f82064c075099235a401b8d5709aa35ac2d285b7185501d60088d6d00ea032412f8d5c819301d40088d6d070e003487882551ab101d60088d6d070e003403a8d59019243c46ae40c980ea35643ca80371aae03246b5902d1ac206ac1bf81851ad212e40934185887e01e409881c8824f35a447b88f31c5103260088d6d070e066c01b8d57019240b46b040c9898a222c35288090f6901d601b8d5700ea35ac0648d61030a3574093888a830b01d46b580371aae06b426280111ada0e1c0cd805b001a43dc6ad8def1bea1e8c090883f1ad210fc86f84fc819313140088d6d070e00dc6ab800d1e1e3574166922080eb00446b68387033600dc6ab8075018606ac0d38d61193a)) (q (ReplayFast.packedGroup 6 0xadc2d5803d1ade017e2618064807b00dc6b480250046356415b8011197a095c2d580bd0c0a108478d8d671d16356c6f790210e820b94037403787d200940118d59056e004465e82570b5600347bd8317083612d46b780371ab6022416a80db00ba354c02f88990079017e0da80751ac100de0118d59002232f401282571ef635bc1f48317006e358416d805f00ea354c1af80871aaa06cc0354075836e01ae3888d6a80bf008c6ac8081096a004465e841b004a0adc12b85ab007b014c89d40378046356404084b5002232f420d8025056e095c2d58053227600ae0da8d53004a16ac6f94023804a16ac0088cbd00460b446ad802b1ad200f46b2841b006d00f601e802b1ad2008c1688d5b05b235bc06c8011197a017c8f8861d1ac60f9c0688d6680bf00f4012802b1ad2004465e8d6d04c610cc56a403d804600941688d5b0b56004401e8cbc8057008c1688d5b004a16ac0088cbd005600f62068037807a097403587490f7a49d2015c02305a2356c16c8d6f004a16ac0088cbd005635b4131850524ea194c32e87b91ace41bc78e8d791ac500ae01182d11ab60b646b780250056359430e850707ce0f0c6b3867d0cba356c16f805e8057008c1688d5b01020b5c6b082d91ade0acc01285ab002232f402984c300ea00ac6b38f1d1f06194c76a908921623fb2015c02305a2356c16c8d6f0cba03640128011197a00ac01b817280eb004465e8d63082a008c1688d5b004a0b7c93b405f80560a9c1458a928057004412e8cbc8047017c0128011197a00340158d69208e359c03a8d6504ba008a03ac02b1ad2017c00684c901b600b41c38d6d0c3a10f42834023805635a402f8025002232f400680231ad6132c8f380db1ab60e1c05e8d6f0cba01d4206817280eb004465e841f11c5008e0088cbd083e12ec041802b1ad2017c01285ab002232f403a8d6d017a35bc15d8023007a4352011c011197a000c00681b9036e35846a98023025e1d04098806e80eb00942d58011197a00341c380db099a35bc2ff82bb1e36015e0488d5e8057017c01282df001a00ac6b6838701b6015c0478d651ba2084c1244057802232f46b68433004a098c02b8d6508022b5202bc5fb0962004465e8433004a098c2d5800d1ba235bc26c84d30d5635ac6b390d9100a415440387bd103a1d2c8b6888d2452167c6ab8131040a0df491a82f31ab60a243b6402b804a004465e802b1aca015c2fd861b1ade01d412e8011025a32f203ac011197a1d043fe885680af00ac6b2802505be004465e800d007a097403a87490f7a32cc1248213125d00ae30e83130c3a003426b892e804b35740158d6d004a015c6ac861d1d41024628f81b71aa5015e0088cbd04a602446b481211aba00940308057001a357c06790f70962135426784d71ad6359c6b7820b010633b4162900702523da2067cd5f012235a40908d5d004a018402b802b1ada004465e8053001a356c04082bd1bde41cc8038127019e036c25884d5211235ac094c51f129e354a067cd5b011623bc0678d66824f356c0408121002232f402982cf059a35bc6b088731109033e30a86190cfa35bc32e88f081233574006802b1ada009426480cf1ab2024403090f71ab6084421e80bd1ade015c17e82ff059a0a246b081270f3e1e8c82f883f046e09a46b38d5507ce35bc30a92511b523c1c2a0857f1ad5049e00892711979033e165861d125d02460158d6d004a132405e8d6f001a018487b8d5b0582470c23e8057024e125c24f8d671ac612fc32e83b108be203c42186a6804b015c0158d6d189e35940678025017a35bc094809109f204e4149847d0986004465e82c91ab6049c24b849f1ace358c32e841508be43e41fa4139876a0ebc6b381771ac502462218d63075e004465e84431ac600fc20684c307ea201c3a58090825307240158d6d004a033c6b28011197a04a46b381771ac610546b2802b1ada033c01281291ace05dc6b183af017a35bc09c91d082ef110c55a41398022094c65e41299aca00ac01280bd1ade130c02b83b5006e0fd43ff905f05fa0bfc16482891ab6084411b40378022352a012c0cf1aca015c0068d69004a359c09c8d5b011243dc8788d59025201746a98011197a00dc44b82c302ed00de0d481b5006d04e66b28057002232f46b480251ace048409c81cf1ab20af40cd88971be6354a0e7c0cf001a017c16588c2827300946b38d651ad204e40e4d0951ab104e602b8011197a43643ff905f0242084415e88972212357c6b78873046e0b3485a40259aca35a425a8011197a106c09080cf00ae014c01281291ab60bf46af82cd1ac221cc6e79154825300346d590f6804b033c006808b21e235646b284b50242015c0088cbd00a604a46b782cf01b6009402e8d530336356c338828706e204e46b0419b896a004465e812100a6357c1c68d6110e60c548aa9073129504a60088cbd058a094c0944177a41a3582094c011197a04847b640cf9aca036406782f9096203640088cbd00a6000c006828902521c1c17e829f1ab6020410682531ab2357c7c9838d1aae068c6b080e503560afc8448ea10f4a42c4122826902ed04a606c82fd024f313c09440cf80ae35940088cbd019e35a409384d31ace4364403874b025b00f403a4127896235940088cbd00ae033c6b4812108361cac6e480d9189e) (q (ReplayFast.packedGroup 6 0x7264b280c6837709fc10e40d181a21c5a0cdcfe9063905de347895a82e71b7484741678d1a0a3a0afc5930a123c2209cc0230d9e481a096c1a903c504a60a09040824f04fc8f741218c36480a08ec58d021f1ac4389410387ae17e2068c721074e0e948d58714819f0b5c86840c5a2661c5a05bc7ff0e860fcc05b8068818706fc10140bd8ff21af42f540ad8b0e16dc264852a813706ec0bc40918cf60abc2698972811f1a3c6eb407580ea34341298eba80eb09741288d0a80d70d0c2a840658d2209e41a882ae80c70f3c722405f86b2067202dc10f0222292a02bc10f0222290a01fc08b09a2138a01ec9fd0a62280a01bc69709f100ae34a85f6804b1a4413c867a804711ac7a640138de6216a008c2db0d8d003624d847880170d5c1d44009809e4652003c29d08ad00163478d4c800700942d580051aca000c00384d500ae35aa003c0071ad200146b28061002232f401280231ab2095c2d5800d002635846638d5b001217ec6f790210e8228bc8b140098026358400180071ad200240028d6500c2004465e80250046356412b85ab001a00ac6a981af036e35546b580871dea0b946b784310d3e01bc6b684df001500ae0038d69001200146b280231ab200940088cbd0a4635ac21885a102ce207403140138056000e0038d69001200146b28061004a008c6ac82b7002232f412b85ab0006003401e8d5b006e358c01f8427002643543a08083001e408441d8d67047a133c6638d61062a357c6a9812f020e49b201bc03d1ab602240038d69001200146b28061004a008c6ac82b7002232f42d58053001a0eec01b90570106359c2678cc701b6358416a8d6f080e00146b280831ace133c0118d5909be26343008d6c806f00f46ad8089000e35a40028d6500c20094006803700b6102c66380db1ac20b54203405b804a008c6ac82b70b56004465e8053001200146b284cf1ace020c3b1884509aa35ac00387551ad100f60038d69001200146b280250046356415b8011197a095c2d58053010237d466f90570bf6210c83780131ac60eec01b83e712fa359c6658d6e806f004465e8025004635642068166802700fc2139240800f00240028d6500c200940118d59056e004465e82570b56014c00684c9000e02f41c380db05aa356c040801320ae37d483785fb1af23e246b14013800e00146b280610992003405e838701b60b6c02d4007800a35942648061002232f401280231ab2095c2d5800d000e016c6638d5b00be17ec7c48d63007e004c406906f20e6019c01e87b0802700dc0028d650992017c2fd840b075a004c6b38d6f001a0184003805b198e356c32e800921fe117a02fc0131ace35bc0028d65099200340308037000e016c6638d5b0cba008c6ac82110012009415b8011197a095c0018def0f3e417c405826f065e13e423e84610a82057c08140078026359c04180051aca13240048061004a008c6ac82b7002232f412b85ab001a017c6fa80070159017e01280231ab20adc2d580131ace020c0088cbd001235bc0028d650992095c1f0805f1ada17ec1784007801200940118d59056e004465e82570b56014c001800d1ed23d940038315205e0cc46a9405f8026359c6b780051aca132400480250046356415b8011197a095c2d58053001a180434f83a100b735840da81b91cb500de6b780051aca002401280231ab20adc0088cbd081a10f40b38d6d10c6180435240139ade00240028d65004a008c6ac82b7002232f412b85ab006e358400983e7081a10f46b683110796148c0dc8d6a802717ec01180051aca00946b780371ac200246ac82b70b56004c6a985230e3500de0028d65099200240308011197a00940118d5904ae0034663869f1ab635b421e83e70bf605dc6f78d63204200fc3a0842b10d500260028d6500c200940118d59056e004465e82570b560034258800906220b946b08cc71ab600dc6b4805b00be35bc7c484bf1ac6359c01f83e700ce10f43a08d6d204218046f74037806e35ac01280231ab20adc2d58011197a095c00483111ac200146b28061097212cc6b78d6701163bd202fc00d000a3594030805b1ade12fc6b39047096200940118d59056e16ac0088cbd04ae00241888d61198e09b202dc0371ad600940118d59056e16ac0088cbd04ae00241888d61000a3594030809b1de900de01280231ab20adc2d58011197a095c00483111ac200146b28061001a12dc26284bd1ad235bc6b382db208d0026001800d025e030c0028d65002232f401280231ab216ac09885231ad612dc2628d691ade02f404d84350246059c6b087911abe052c0628d56800b002406180048013008c6ac80371ad2002401282b7002232f412b85ab083e349201ec003001a04c408e926e8053131c0bb40098c1600f2002c00500ba00a425d80091acd00a601b8d69004a008c6ac82b7002232f412b85ab0052019401ec605017a35ba004c0371ad2004465e800d208e107c01b8d69004a008c6ac82b7002232f412b85ab1dba35bc05e82d50c0a356c6f787a72042201c3a083f7001221aa002c0371ad20fa401280231ab20adc0088cbd04ae16ac6a9803d0bf6017c6b780bd0c620e1c210805b098235ac0028d611dea34c4701400584ae0c5412087a320423efc3a08949000a21aa02fc0250046356415b85ab00bd00f601280231ab2) (ReplayFast.packedGroup 6 0x1bf42da442187c60f7c3498dda883301f40418d8a882b1b54209c54f09a2282a207c2e31689102638f91b4880f1444287803488032eac5ed835d17910fde541868314d50fc625c84ec84271c7c10943eb804a134c75743e18ad644f21d1c285234604fa1c9c6910bbe09dc33b434186a209e487043258c921bb218dc0891d710c5e0e28341131d0ad61a7834484533d1479a8eea80b7016c4d8811513ad074e38a91ab0e2d04fe01d80e5027e019a0cdc2ff1e2d064655585311565062e39083710015052e13c91da82771a243438b26821b134c4b440bf82b60ad2024ce9b07ae193a022c13b06b2011454283a302760c5c02283f106360d440248bbf182e057408a83f6809304ec18b8045184601240ae813b008a3eba024c31b022a0fc40ee83a302760d6418b804514e60d440c587870f061e2c7ef88271fca41a445080bf0de61bec5c280491ce502fe8d88bba81330d7404c404587e20c6c1d1831706b20d441aa87010e0e0a2453681d30726011405f409983360e0a022c1dd07820454281810d03ba1bcc11487c70f921f043c488290df61fb40c8818b0a360e1404680e102b614bc1e48045091a1bac374809910da1d448229127064a081c0a5814f19a10c96192890d029a3352192c9e719aa498c2574229822a22845c1410d83ba04c40868207064a380205fc39307e20d64380835107c20c6c374863114a628ac5408a5906ba140c18186f30dbe421411c87cd0fa21f3c3e087d710e2214c3f7830f045239bc7ae85c90b8e17141c0810b1fda0b843d687b30e5e1fa405f80590d4618421c9c31706b229c40e983f103ba0c5c1a8831b177246c43e087ed07d60e0a0e9c31707460d641a88a6d07e20c6c1448c15177a29dc0ae8503022a0f048d881d30f7e1f1c7f28789105239ac2a582d10a3612f42428045072615f441d874c87e30e8c1aa8bd307e20c5c1aa8bce87e30d541ac831b06a22eb452f815d078246c42d18c310f7d0c6e1aa8b5d06a20e8c18b831b16ae2dcc1f88b6e87db0d747a490848297052c10343e182760fb41f08b7e87ff071c0bd43e186aa04ec1f683e117b50fde5cf83d191423ed41c440498a0621a4735851b0a5e15dc32c84830bd201241e843e187ee0e8c09d8359062e0fb453983e105123ec438090870f7e1f1c7f290690f120ffc0ae8c2287ff472c80a835b182e2d945f243f7822a0f821f6c3e107460d541f683f707fe101c08a815d0801101e0ae8115210e1efc3e38fe50f12398c5e985a310d1100620091af202910060ae90870f7e41a41c48b9c87ff0e8c1a88bbd0e023fcc1a8852f175d0fde1a88b5706aa0e8c1f083ed16ba2dcc1f8c15d03ba2d3c1ae87d507110fb6380831716de1ba43218c1b04562b9a1f5c35d172d0f861ac8a4b06b204ec542870106b21ba43218a2b06b208ac53e431d877603e4205413b8a620e8c1aa8bd3063a04ec1f090870f7e41a41d1831706b229dc1f5815d18290fae8e98b9c87c30d441d183398a622ef219ac53116a50c761d1849086370d6452543198d52353215bc53116d504ee15b813b169d0bb636d86370dc90ade08a82b6857b19146ed42b7874614c41ac8a768057173c01542b5a39e0e0a09dc13b066909ae2e28ca882770e8c1aa8359139e0d7418386f50dba0e8c18b835906aa0a24536813b0fae217c7ae8339056a0e0c69087ef0fd604dc89387cf0ed60c7482f82bd042209ac32b85130fc10ad618386dd06ba04ec3eb83391a463d743708141030226a415b831f0e7a1f3c44187ef0dca0e0407582b504be0bb43dd87930a62078a15bc1d102360c9c0aa413b86ba0c1c36e87cd0fda21f4845831d063e0e0c1c0813301d60c6a07bc6dd06ba0c1c69e830f0f7e1f243e087cb20d2220c3f6918b0672422c1c18381056e348c07b813b01d60c6483643cb8b121c5c7a981bf01890f0e3418b68878305741a6c11506990ede21e85f0875f057460f9086866b0d641a88334874f162489943a387461c042c4899d06a20d548998f4e80af015c08a89d087470d641aa87010b1216e40ff81bf2475084e38b816504263d4a1d0c5090a4d0e4e06f809887130d7419c431786a20d54380831686d715a452243698ae204546c743658a622eca1afc53318650d368d7818a866b296408a8b5686231424188433197461a045d4431b856e0c668288770862f164c7428717038a0312161c2c3057e3b3a189cc33201e2a12188c5931d0a0916646852681f3166c07c4237834e09120e7c5d7039d05de0bb8236824f069c09342f381da32e2178c4190f850b961a88b7885b307041f542d789723dda168c5711d890b2e25d845c85931c9c92c429f8bae48da149c0dd242d0a3626391fa851704dc8f642858302478a08ec71f023909b603e8d7e82fb070c0be426986ee46b2131c40f0e89098607990c484b70d4c678425786e62d0212ac34f15bd09362cc912484931cd471242478cea19ec26b8eb6848b037c5954039851a00e2120c4c7156908fe1c48392847b15ec41d878c84770b5c126423781421a5c4ad42338e421c5c885852506e62e52068c72101a108c636f8eda843b321429442178d2e3b32109c4cd0021062e08a85710315082e26684fc8407053c03c41f383e6036c2cc8e7883e7165c35690a483cb16545c641d5844a089c5bb41cf8d52353433e86910e9d)))) (q (q (ReplayFast.packedGroup 6 0x1f8e75f859b0cdd18fe1b8875c8c6f2f143198bc288a71bd43788b80818318dc06084528c6f03043f186370c621eac24882250b9614c459a46378c6e030631f8eef018118fe5f98607870e16aa0b2c53913c905862c48f4f071e16da060c161018205922ecc727119913d6298880e82c3124422987e30c0e18dc5f985e508a61b6406087e30c6205841e487ab0b9617646058afb10ee20a4112863e82072a043198a7c81831f8c1c380c109e61792060c7e3018213d43f186310206114a3e4c531169103063f18387018213ce279885710b103064328491018221145678c0b0df61f248e648658de20eda431c53122cd216e2b8856f14811e9e512857315b518fe31f8a3a8c4f46cc1d440c18fc6189c27980c1070e1f42305c63b15611026279866f0b92163c204860a8c4f1f8c31884530b9618da229c76f0c761eaa060c7e3018213d4229860791ae18da229c79708a617962b4857114ed114e3f190650ede179434083b78a6230ba060c7e30c621e9c279885b23821a5442c86d90b9e0edc31384531b02181c060485b8fc61b841c388570c691e9e37083270c621e9c17e885b238240ac3188e7d0f55216e53386e10fc618d473490650bc921667a78ec9209d215e2018f4f0b12413c091852a8dc714c45cc45e58dc62bec3b7884509222cc418185e50a263dc2422c5311739172e20191c10b9e172c46d484186062e0a41fc6dd0db62e82229c6cd08a520d67038d7d189a39d2413c6f50de22af2408c6dd1699203e29c89de8f371e6c319863b158920262988b9a8f3b14e43ce47978a622bac3cb48058ad215bc5b347fb8ad215bc5c745d9870e18c4201850908a6432c2ec907687c30f8456c856d143d1fd62b8856f14d11fae01080a68ec70d3c3b147e98ae215bc52747b18ae21ec22ecc12b0bb10c5e2c283171cfd1c060e38700884b31a469f8d3b084a35123f2c6d90d260baa3f1c3870b562fb23eac6f50de22f1a3e8c66f1e9d1f0e2b8856f14d51ef62b8856914451eee1ac88ae8f73476c30f86ad08e51ede1e18b7c8f6b460455147b38e4e3de222ccb6916fa11645b745bb89e216ea3d8c56f143d18de3d586370f5f14c461547ad8ad22bba3d5c53115dd1e9e06c84fa8f4714c4600479f8da217ca3cec531140d1e6e5eb863715851de637a87788f2f2ba431b8c248f2b14240f247818d9e155a3bfc5690ade2b621b5c57106d50ebe2b383ae8b171c7c2c580da84271c7c10941ef8e3e07bc2dc858f0c151ace35986b101b51de63788bc08ee71fdc20189f48edf14c4613476d86a2420a3b4c50b0bb11d8e1b686a28ec31c9c0fd800a8ebf04546fc418d831a15323aecc6b0e29084e10987128eab1aa438d41ff81ae07fa3a6c1690cf91d262cd80da83a71c841c881d28e8b1d14240847f1b751d1679884871b791cf6623866e8e33163c35a8718821f166c0874737a32e48ec7fb47358b1a163c1b980da8b7f11ac2df47319b6e445403045b586b216d2395c2fd05511c1e0e385930e0332140bc830b22dd0c6e16481ef0b1e184a02ec05d0635109e02e8426880f0174203421380ba084a0e9c05d03a5091e02e824683e701740f9403f80ba00fa2ecc05d0bb11bb602e8f9c80130174004464180ba1902008c05d002109d602e827482eb01740ba46c780ba3c0a355c05d21011a9602e8e788d4701748c2469f80ba230a33ec05d237519be02e91a88cd701748d5425b80ba096a334c05d214d0db602e836c8ccb01748bb465980ba45fa32bc05d11f518b602e89168c4b017487b462380ba331a19bc05d066d188602e8f6a8c3b017471a461b80ba38c230bc05d1de9185602e8ef88c27017488640db80ba036a305c05d1ec500d602e80348c0f01747af45ab80ba16242d545f997e22d8c1158ad48beb1774596457b8b0a15ea2f8c589209e01744af82128bd70e6c75741ef80ba1c7c0f7452d8b260d5c7918509217e0dd48ad910f194a3cb40978665219a14b2271c05d1d5a190427145cd8d2e3f122e4c05d023a39e2143c28724560b4c38a45bf8d1e0c622dac697014a0aba1e5c71f0795034602e80d08b67175c354867c8b57084c827445d86a211722d3c279228600922cac0af02cd0bde8ce82f68b0f161c1a192068b0f1a3c23587110cf115fe784923d0d9e15f623580230b66156a2aac5850d9e155c33685548af73b64603866b1dad0e6e02e839a8aef01742c288bf042615522afc6a923a915562c290028a9f0ddc35787148a3f1624288451d8d1e24b2288c6a90e2514162c990be89d71a4438444e98bae1aa47798676823f1bcc7ba405d91ea26144ae84eb00ba047c274872517de3ca4491822b12fd13ae49b8ceb023e017479188aa89d3249408f44e38e4e0d5c82e44db84a2310a262ce0f04a6336a257c4b507e512b62a08472890715040b1447b8b02247223cc35d23423d72230c6f3237101861ac80a50d2e0ac202ec46100c201742958589124902ce059806888c30c9c23044638d0e17047db4461a0f6047e4cb811f0a6216244bc445d8d2209e478683490d9a1b44384870d1d5d03468d480d085e30bc46a78f571eb5116e36d86dd155d114e36886d30c562d0c7b3444d8cea19ec16a922485e32d841788d46885f1f3c8e3442d86ba3b6c6d982ec830710b40c381831c1510b600181811b3d109e04390308847) (ReplayFast.packedGroup 6 0x1c24d4c4e9243a1d524d2c6af0d5a036a4cfc7490d4925fe4bf8ae08fab302c5fd87d5108926762eb8691019f1aa406783191f1a18ba4c2c98515e50a1e6708286932f1c841b991b485b7057c16d48099012423a407c5d70d52073c92947d58faa203a16dc5090b26164438b82db0d6a03e42698fea819f1aa48f99251019d0cee19d8e6b132709944c7c4550c3d1c2e589868b1721023e23592070ab61b3c385808e809301240b34463879e118a4c2c68715b9260654a868b15b925fe2b0856b15ad1f962b887e48d7b1b94847887d0de61af437a891d1096018c5d847198e42035406b83750e31238e4af8b4490cb219447144158d22175c2888415063125264a48c2692fb142436a4979987a1a0461c487590ea22de45b85aa8f731ee41de861e910f143444349759b0e37c400145478a8e400438a4969879e13ba4afc68b181d11b6236895d8d5a19d24aacc270d0e300a2bec5710af9033e2eb86a90e9e13a433b80cf22e104e61c481391eb9202636d86dd101115f62b18a348aab16142aa857d1cfd254e2b48bbc929f1a3c175494d8ad2158c60a413984ca056c09c494b868a07141a5490392062d124a4c689166916062c08524926f05cc371492f925e30e2499cbe90a6a30a2497c687181d0b563478f4d05aa19d2492d189166d248e3568c20923b1bcc37a8bb488d311a47a6435f86be285248bc46f1a21243609d8b3b0d163022481c689187123ee15382b10d2231e23b4c8ed0ed10c567368f2f062a3b9a436c3dd10d923de4ed8239140116f62de85b9099613e241ac835198123d682784cd10b11da62eb876891e710ac66048d1847226b23b4d0790ed200d2461cd131a3e38b244fc25119ad0f8e01883e2913b055462e46278cde189a41ac253106918168f9812123b5106e20d8d148c0334642088d168bff17fc30086051e6d17fe77185ff1dd9106e771841b1dcd0b5616a828090db0bc42fc4487847220d2148cda505223b3a212c48710d90bc621282f0911b09746a448798d2e391a272c4e5181d218e16786b48fcb158c510403d8fca00f449d85aa900b08ac0c847e5807a2112342c11514511a0e37280bd90fa21fc42580bc876f1bd40b9403d8dba0304372887d0f8200f45be91cd076d145678282b0876f00f45418805007a0eda1b2c6f5211d00f61b2803d0a2a030436e86e510fa1f0437886831c764734342468391a216aa28ac03d06ca1b7437880c110c61a0a01ec80506ca00f405085148d07179484745158dba0304372887d0fae14c45de8dff16690d9634183650a2a011406087e510d3124436e86e510fa1f048e68ace8a2b1a0c36e80c10dca21f43e085151fe247347e145158dba1b9443e86f11c76423c43486dd0dca21ec37885150606292a426cf051a2900f6060884d007a21e437886dd0dca21f43e0889f113900f601e8eef109a14c45ad888d162d213606086830dba1b9443e87c111851a0e44c83658d061bc40608c0b06ca1f0c0b9436586ca2016777803c8d071a0c34a86d9008a0bac1b247a38a6a2d8a341c0c10de239a43d1868302e51e8e01e8365008a349c2d5468381821fd419e885a8a2f0c0c3af41f9909a07e21b2c6f10182145c1b287a314ce05ca1b2c5170dba030405088f30dca21f43eb85310d062c846ff83648a2f1bc436e80c10dca21f443d87c10a2e14c429a868317be2d9c2e588a117fe144c43945178dba1b9443e87c10de214c45fe8173100a145c45048f38dba030437886e510fa14c48ab88f28d071bc434148f390be14c42b78bcc91e332948668e8691df15a42b18c1091c730442b38a748d071a0c2b781728d0b1a1458448db9496159c5b748c394be47345ae45738ae605ca44fce3b147e089450e489d96024734519488d844a227201ec03d0a72284a01ec1650de2030436e803d0a72227c372887d11861a1444648c38dba0304372887d0f82267c8e689c4917f1b74378908e913f14e401e86dd0de2030445f86e510fa1f04461889f0d0a05cc28b856311420f2c73089d0913f227c2d548c38dba0304372887d0fae1b844e480a11bfe27a244ac353118500f601e80c10a72275c36e86e510fa1f0418188a1067a24cc34a91cd0dc2269415e8513212e26b219ec6dd0dca21f43e0833d114100f629c89d7018222fc29c803d0dba1b9444187f310fa1f041ac88a10e620cf446d86d91129236e37888db13fd0cf628c833c807b00f4470c53113a500f636e86e511061fcc43e87c10de21b844508731007a236e341851702e523361ac88c39a0e16aa45fc53913dd22ae02288ae915325ec73888ce913b14c4560489980c2406c2da45cb8c8a172a44bc6d906b2225634a82ea912347cc154488d9c7626c2445c2af21720ac2443cfdd0da9221689c817290f31a1458c48758b56033442c47498b3a1d22439c5c522391cf61b8873c87e303bc1f8442d8db610b201cc0dd0071079e07681e6845b191411645a786a2169a20cc07f0831198637886608123024433b487180a640ba2edc4b3195d130e26185da84eb021413a426981aa09a241ec1b3107915262b285488e771a4439d41e7835a079a0baca6302e91a8e8bd86a2862f1b4c18b92048fc31ac406845158b860cf428a87e090d715a45ce48699c7629f2432c5610ada29ba42bca310ada2c3a19bc37906ee0cda407c0c102e5)) (q (ReplayFast.packedGroup 6 0x47cc38a84130cee1c0c4b140bd89be1b8403881f9017a0f844c2841509d205cc0c844e98dea2afa20ac72106e20b9420a8531155510564c286dd0dca21f41f08817082902f60fc836504562d3c0fc8365017a14ec5aa874d110902f629d84df03f20d9439086e100e21c2c27a8393205a02f427488108e1702f46f08810817b1d34372853122722d9c1e780bc8a7707e41b2822b00e2137c0fc872106e20b945be86f1227239a40b98b4e8a3f1b743e4436580e21dba0fcc4df00e214ec4c283651d82147c41387b102e61fe45d481f91551147e4c28ec106aa1c8434887b10e16147c22d470b8dc21af438585850a22192a1b2c9850f4e2ab476086dd06ca2aea29dc53b045614ec760877916aa1e8c5be47c399ce2d423d1c30d0f461b744b48b468f471d348474779a09e3b0427a8f4e8e9b1a1c5b4470ba11e30fc384453ba09e01c45bb8ec11e9e1fd427a8e690ef22f0c0b9830518ee294227ac6a90d5a237c33742e585ca1c5a26fc4df09ea14ec2f9c22b045e14c4546453b8a762a8a2b9c531160d13d626f80711d8224342b984f50f620ede1178a89076e2a1a2b9c071121a3b042f98a9b15322a7450c86f50ae517ce26f853b844e2c2227ac22b09bf01c4229413b82762aec1db8aac88a72bcc5bb822516750fde0b98afe87371aa4827436d9f460194042809f07ee0db41f586d1073605b478644158a622bb21fbc2790b4e29843b684d30e990f6684e8b3a874b0f3c5b4430d8456216a0fec357001622cc1d241ef813e014202bc057134d03262fb84470be502460fd8357033901c604880c9007a0d5c0388721115d01c60f780710ff60244064803d13be1b643708c0b01421c8422988090b9e14ec27a9065057a100c4d4873703ee24420f7c091019200f444d81fb061a0fdc48d81ee83170f641e9825a819301c442286d913be0244038868d0b7a2e4442e8b830ade1bd484791370e1501c606480710e0e00f2038c6e10122032401380710ba21a540b38359031627444648e9b0db226743d1864e80e3059c74d8e87122e164c742807109bd062e38380c9812203240fe818b13be1b7460580a1082908ce2848593046616423bfcc0b082b209c3bf908e8193062c36e89df0f86059c74d86e10c0a032420a864e8f8726043e141fd83fa278c2bb818b13be302c36e87c38dca21fc573846115b916f61a982ea89e7043c4cf418b89e600f4383818a89e713cc0c5869501220d643708e9b1192059c2e889d1112e16f41938bf317da195c223812b02ad16f634a83590ba2059c4e888c91d3627642de47a38cae10e44d445bd97e62fb40fb86570256054a279c18b0d2a1b642798fc5007913ce0c581fd1d36059c5f6841588723a1a0fec8970121062e20a84f303fa062c3ea44f3812207f46d1803c882b07f4478418b812207f401e86d90dc202840fd87b3031643a420a41fd8dc23a6c0b3860503fa0c9c17f89db0d8a34a220ac89b03f645d4194891b0b150fde0fd87270b790c3636c87b283fb024434686d906ae1c84384416596121a2c5b4409181220c341fb8531173a24ec29a816503fa2e2a1fbc6dd061a277c20a86e510fa1f041fb91cd0f6d105620a87a3082a0c3404887e9125214e40fe89d6882b0c343e1841513be145a20ac415150507f60fe84f31c6d1fa64ef88688a2f1b7428b46bf8b26416a31ec1150d7510564ef88be861b10544ef81670fd22d3c74d830d0c8a2e9436d8a53022a0f2431e83d70c5e1c2a31ec6bb0d7e45422cac1151056473220ac6dd02ce3a6c186843907b21a342e888c90122277c36c86e510fa1f0420a84910eea08943dc835513ca18f220ac9df0dba1b9443e87c10d1a024436c84150eea089449587b8882b1f0c4ef86dd1d360c3432286050d1a024436c8b7b154608e44958b6914961654584868b01263154847430d861a14d45c5430d97da1b8474d864f02ce3f546fe80910db21c9c4f3862f061a10524f3c7a313be1b74372887d0f821dd411287b9a39a28ea3bad1cd14551c1e34a86d91f890f5e6fc8113060a2e0a188c6950561033e1b8905b0e0e3afa057c15d16dd0246370803d015e033c0b38e9b0d1a0f5c02283d50ba2471446486d906220244139864f0632126c17e82b0880f0d4413c8090862311ac0118277006a101c3ba855c819f00f40b380af0c5e0c4401e81671d36033c21c80af0ba2232436c87b913cb09dc32b89a98a1a4502067c03d02ce02bc3178311007a059c05780cf0c5f1cec0278064819f3a6c370864f0d1a174406740c98db2273c28485930c5e1d5419f89a8815f00f40578e9b0c8a1aa48278bec815f00f40b380af07ae0322057c0af019327945f640af807a059c0578e9b13be178c370840d0886111c193860505fe276c3d8898108b6423c6498c57190231240648c9e93cb00f44f1c8c90b55032614a80c8889f38e43b8413b8276113a4efc6311d3603024edce9b02ce111c17f8d2893a7384c1298cdc889f2a3c3458ada849306dc12442f185e2113c2fc49d184ee02424a4c5691669103e2078afc8ed3240c29889488b671a443b444e98bae1aa4929441389d2104c2d949cf8d52476a4e0c8c9134926f61b090990a4d26e66e98d1904a234b2207c40f17b518be2eb86a9053e3eec31747f78c620a7c3fb49b188ce036a4d6c3d51bb101c627487550d52) (q (ReplayFast.packedGroup 6 0xcc117803d0ca6079c11582230dba1b9443e87d70dba297c52c8f5d06ba3b2c8a787388273079c36e80330dca220c43e80f7007a04e4525815f03f2236c67b8b6e83f31fcc347868916ba2c241a8827903f20b6c5b941f98d122c241a889290e3e253c17286c906ee14e41f5858b13ad04e601981e7007a03dc52586dd0dca21f43eb80af96ba2d5c09c80af0711079e0198b4f045e00f407b81f914a608cc0f380a3161a1bcc2b3863c81471a3c1a8827900ca028c0c680850cca1a8c4a58337134a119c33c41e7845e00cc01e80f70aaa079c012885683cf04540f34233806608bc529803d0df22c4c2af8ba521b621f43e08825046507e65a781f910ba21120fcca5303f21d7a11ec30104790b6e0ee90ef0709044e31987ae806700cc2f18631018218e43b985f8819f0d3c06782548067044c01982db0d021bc418a822b0f7a05ca16dc1130de21a0416d80339d82044c186833d061a00cc18ac6e110090c36019830d022500ce01980f70d2e34cc2d5403382261a043788033062a0c6c1178335060631da19ac531161d0c6e1178531146d0c560898033061b1a0437882db86d60ada126c5850b920b6a089c24d061a0c545d486dd022608ac34243158e420c5418d83350dba211219ac31b0dca21f43e0822b0eea211218dc0f70bc621741eb805b0bb214d42fc430d861a2df218ac37105c90c3614c8490858b175c354924d0806491a15bc51f211d0a6645b80f6849b0a642f98b0905320dac5be80f70d120b143e486dd211e1bcc15b834f06e245ec390824d20b614742cb86cd165e036a162c36b0f921b7484786f506690a667608033914616aa012c46b004a169c367803284eb00c40bc41f9860a210207bc1f901ee01c460441bb861206ea07bc0f7005a00f207bc27501ee01c40fc87f5053229f45bb8ba306060e1c63b86f51e9e413c1cd863706f2269214cc299073615dc41f86e5211e21f437987c116da47345c9429994a205cc379857714dd03de14c868b01ee09d60fc836481ef19fc0fc8071058a0c3402281f31746045407b8bc304ea1b34175430d83f201c459d42c583f201c453e4299805a01c40fc8bd884eb019439d8f0d1d4a3e8c13a801d038a05e41f5858308de1e0211ecea5108e3e8a119c1150bd23fba0fcc23d061a0a640fc823d0c7600b401e82c50dba1b9443e88830fe608ac18a831b1f460b7c884823307010c6e1138b02862b01c40f987c2858b08ac5a3429983f208f4016822b16b107e611e830d0d0e08f431d81f8847b2b74016803d00e208f4319829915ee08bc35487f707b247cc928429980e23cca11ec7b10d0e07e61e781f884670d6c3b641f98d061ae435b884e83e71d345bb41e78d761adc3608df88377177c0dd419f8bba11b20c6c5dd08d102f62b3818c81230ec42ed40438df20a62019c5870afd00b603881f9017a00cc0168371008607cc1d980910d521ac40cf409180e207e405e8033005a0dc40f983b30dc2010c048838d0e220dd446f89a509c60c52048c38d0e220dcc1ba835702fe0df42a08091118a067c32087e10962192c7a18ec71e8206b42d2823d03cd07ce0168043006622940f986b10cdd07ce03881f9017a00cc37088a5005a010c388837106ea192c90181f30d4a26942668e6913e63ab4119802d00861c4403880330dc2229435284cd09ae192c162845110d90b16270852a83e70dcc04886b50323134c652404380e207e405e8033005a0dc40f983b30e42010c1ba8713058a06440cfc37106ea0d5c3378087010a067c49042c58d2231d491c867c80871c8403881f9017a00cc016837107c207cc1d9838d06e60dd40bf86e10c9608ec46f8eeb1d8e328433e82c500860c5673481f90dc2192c6518bfb10110b168c682a50f65010e2588f45058a0a2432986910e26134430984d50cf23d0479a829d01da1a9c6df886100863872119ce7d08b507ce0168033114a19bc0c8c59b214904ee390892281231a4469981f2805b00cc03881f9017a1c8437081fd05ea024475f813b03220c6c11987170d622ca427d872124761d2434f801b005a02140a3810912ce24ec1f2874506290c6e370807103f202f4019872103fa0bd453287490e2d08ce370807103f202f4019872103fa0bd40488c6b1d7d06461ab872118d61c5c35885991a0e036a09dc72103fa02ae17a889b06350246019807103f202f4390836d1d7e1aa446f923b134900ce03881f9017a1b840558033076e04ec1b8809107ee1dfc36e8190827707e439086e103fa33e486786411c86028409d4033815601c40fc80bd0e421b841db86991ef21b2c364841306e61c442ab90cd09a611d435a8033205a18ac119865088271c8475543b780e207e405e80ab0d5a1cf437086af0e420be40fe40ab80e207e41f080ab1d7e0dc4827813b97f60edc09d83f797f627cc48681f907ed02ae1f0807103f202f43708ebf06e60dc405590a5082a0ca426f8071121a1b8432584131946116e4bf845b211d1056370807103f202f41f08ebf214a02ac1b88373121a2fec26f841508b61af226fc5d7101e494c91f91fe882b07dc1ab864b0476104c1c688d9245e068a209c23b0c960be473e40ab86e202468c680ab012200748cb43b797f6104c591822b076d104e2b982270a622a821f0c7210b2107e639086e1018218d43fb86a90bae) (ReplayFast.packedGroup 6 0x3c742218e9b07c90eb620683bd075a12141208ee6890b137420692690afd0eb620684950d8a15fa0d9c07d1c22050c07981b720223894159876b084e418c7048ebc836338440c380f50e821d0c835906302c638440c381b303623ba476f84d10c5a18842c340199c9e3844079805503120104041814302661dac7df90630eca382408c847d090a3b84026844507be0eb425380188bb304cc72741279c22060409385191a2a3b84094c3bd009a111471041279c22069c0948ee70bb2478428c8ee91dc2148c7c18ee30a82107c09345d9834e384407a8e4f04c214643bd8ee102c617562a08f828b9301cc2cd40eb81d620022d3cf830b371464770458f88fa12041ef804f1b4904b67088143039607040e38e4f1d7a3a240c0812c87c7408c86483e28b1b1b1468a406f8286103421d84391a2a03a4272881d20de2934037458b9f0e3452272c47d0936139427345879d9e00e47694583886e0ee22bfcee7086234520d4c1a9025a0fcc3c6457b852603746e245738566036a2b5c2fd1da50fce3fe903707e600548364569885608c22aac8e713ed15266718e4e8a77107c29cc3b509763754149435f8a3a3b820c2cd3910f241620a1c51d1dc204c40c28142840b08145f986ef06bd147e0718757012d050e68a81431c21147628c8e10897312e425b8eed0cd63ba2272c4b31dc911762918e4e867b16847744337885610d420f8ee11dd6090c77142e38e223b7a16dc5d52241099e38e915b21a21c520fdcc670e1101864358061067a0b6c13381fb1e320b8c3d642db85b60cdc5be42db85b6018219ec5e500c20a2419b80a112a50cde4ab815f129905de36b871d02ed0b6e11287ac83f70cdc4ab87ad03f61474115833c83f711942f241e583ee01da030c06105b6255c4a484e50a3e461c07c88ee80c3255c4a4869705b617942e68d330d9607ec0f2867d00c10b6e16d8956882b068413290b6861b05c422e42db8a3e252429c82330bca0b6c20a830d230e3c4c2f245398bca13a428e430d8a720c3405fc35d017d14e62b48bbe8a3f25242f2836d12ad14762b48c2683ff0dd491d410583fe44642138dc70209145e5ed8b7f17562a147a58c3289eb40cc5bf44f185fa242a274c89909cb1b642e644e3a3621efc7f290691cd6264c73944e18a06045484d40bf814a0d646db81a103a202fa26fc265131e153226bc0e5202d130639185b71e42130483d84cd8a4a14ac28681068983397c37580310a16041c29344b18aa647fa253c7530442367224ecbab01f22e8a23ac0f508e7151441e436586ca2c2a236ca9708da2c447a8446d95ea2c4459e44698dc226b4038446586ae1b6439082e8846317c41188bed17f1101e1ed81672325008e34a85d1004e09e40b38407004618ba118cb6304622c741128ad484631b5c1188baf0e3a17e434a8ecc84632e2c2fc8f210c862fd43188ad516c61c7411889f91e462f2c84287cd0f9e08943eb87ef163a1a54022924a846317e454f87c50f7e214c3e5823106b61c5438b869b0b3a09ac4e08bf688b7009c172445199920944662442f80b2020c25d9056882b15a45cf44138e3e15ea1fbc6932099063636c80250ba209e48e2818d0cca3c344dd83610da90fae36c82e887c712cc23f888e837f40dc3fe84c118f6388a09ec1bf038242fa09bc13d07c604dc0a08ce887c704f44538cd487c322344dc84111a550f6646889a0854f47cc75082a687af00741f143d1878e11ca1dbc2cd1e010ece11d92031e010ec626c911a87573b8c2608ee887130abc80d82b087030e041c4418383063a0c0c18d031bed0e2634a816711150e0634a912e86db1b5c38e8c7286d717142a44247899e091a1b2c11514790cf62b48b72866f15a45e94335866a40d454a4335844e08bc55142ad855a26d411589c4863730cc2b58c0e862b15bc231430d8ad22dd216dc56917a90b2661984e517f10ab611789b6853f1a5c07b42358112021415640af8fae02ba119c0f903f222dc01e42238b6a018413982fc83f3124411587aa811f1a3c1a9808f167207e2047c171011d07ee2cb846482731a3c23384cd094d044e8618ff681f300cc01680f90d2e34cc03081d31b6d03e601980f903ee044c09c40f98e4200cc016835704461c24370823307560ca40fd8371188e0dd41b982350e7a166c49e80f902fa38f211ac3570e420eac30d8c0d0e9203e471e422380660d5c0d1802d0d1e1c0c01983570e4207ec1b883750bc6127439e8223033908ce63881fa8447329408787371ae6221a0fdc72100660d5c1d482f9059e3afa0fcc46b1ee504e637089c9045e14e44704113806600b405580330207040c2c481128207226c081858d0b1e1cf44d28ebe8227226c0fd872706ae3ab42e484f10c4d040e44d8ead09e21a92055c0ab11360b2439a8760815f271c8e540338272178c01980af007a1b84081855f0c69040e08180f7006600f409c86310d1e044c0f3d24d23e60a7a089c633045e2cfa081c1390dc2178c79d40af815e079c09c86390bc617e407b8033007a1a3c16286330bc61e6c0818bc5022630740ae811507a1044e2aa811283cf182c09c40af827218c4019803d01ee292c5a786dd1fc62d745ab80af053e1f6411a842e827303dc019803d03f204e40f380a30dba1b9443e87c1045e1ee20fcc1e703f2145c09c41f98272))))) (q (q (q (ReplayFast.packedGroup 6 0x71c74481810396393c0e881431dce04342d485191b4a06a477080951dc503ae77480591dc6015422e40df9c2203b47738f870b35012e77480151dda136401c8edf0356002477280831c22050c855884920c61e3401b8da5010a012c06f81811d12071c06d82cf1da60dfc0f485a91f2e3b9c222859a81bf06ac0048ee5010621243c68143202e41042cf8ee7041611141af4037835638440a181891b3a03ac0f082891da60df46a1401580723b7c0d580091dca020c70882c70a3a3b8401b8da50082037c08680150b1604a602981b0802b384401b8da501be00e476f82c703563ba40048ee50106005468a8053083e415c771826108b9005620680371b4a384406f851d1dc200e476f82c703563ba40e880091dca020c026807702aa148c77180592156418c00a8d9c806f14747708ee903a231fc094840d037e34540d38ee7099643b492b84a1006d06fe218841f1dce3b8c2508582825300e476f82c70356002477280831c2204a468a8053007603940d8cffb089504a628e8ee100723b7c1638ee903a231fc04a8ee300b204a477384cb21da495c2508445006f0d6401b85ad09ed04a60d580091dca020c0a180ed0b5248b480b8823024f05fc2728e2a812b10ec291889c8123103478240399c22166c048858b1dd2073404884cb0c463b3c0048ee5010638440a180e50072107c19b8ee31dda148c16091731c9d00e60728e1100763ba40e680910996188c767844b0e86418c0938da50312025401c828918e23b4a093c74120ea073426586231d9e002404286170c2a239c7f68ed2812338440a18ee70b52024468a803b19350246708859b1dce3ba40868da5010a185c77681d1034e03b42d480911dc6002477283b502523bac2238126825304a47eb4127821a049a094d055103a0bca048c0850c2e3bb40e680091dca135409480db0c460acc1668ecf1da60fc4410809110863b8435083bb08763b0a0d3c40d082e31740958ee28253002464a81cd0c46239a093cf051b4904367088189001900a606a8ee71a2a03a4029810d1dbe06d401484b90c4a45547674029828600a2086c1430c4200a60ef89c280130d7c01480091b49041692b859a805338440148ebd031209040068ee9020a3a242a985a6820b00a475e8e110312003407a81a70a32049c770878f1f06407c2414029811638440a181291a2a0414771841f052600a474481870a3206c400685d51dc100a6094845500523ba470885530b4e115409480291dd2154c08281c1001a05fc1b091df0a51041622a812900523ba40e0803f09a2345404583bf021a3a242a98f07037e00340bf836102f205ec8ef801d020209f40ab8763020906fe78381c10116148c4d281570fc60b62086c3bf1c22061c28c810d075a3b82094ce110252439c2cd41299dc609bc77081291dce105c0df426f9dc609bc1458e4f1c22104412481bf1f3e3ba2145ce11029201dc026859a84df384420681bf0252166a124c28b1f8247aa0dfcee31c22050c773800d01c605fc0c38e890492393c10e8ee90b4212d40df90f28493477c7d68f111f4d090622a80291c2201040a180df035a06242d18db5001a078c23e81290f223b8482a91eb1dc610fc12040299a2a03740144241899e13e2014cee51c22345401d81430052206477342059a2a3b9c708814300762062014cd15098e00a427d84c71c2200ec0a18c7f08fa126424a84971b4a3b8421580690af61d040bf8189030e1f7c81b8ebd1d120a2c21390091c9e0acc1be91dd191a3b7c19781b906cd019e2b48ee08053384468a803b028608140338741206e20ec1458e4f0b36167c68a8f830a8215d40458e110076050c01482411dd610dc77183ab098615e477681b902463b7a102c35f00522932064ce110076050c26384c91dca0b9c7714017a4b601a200ac289052a3b4c04680c8801b0234006828905220a5422b8ed2801b3b9c0718e11008202543a89055040a3bac1af800d009a005c07a8e89010e03cc727801502863e5c3d0840d08763af477185a918ca12d41fa81ab035a17fc76f86171dd1081600689d906bd00360068d15028615fc440401782860d7c12483ad002e3454440800d8512023400680c988ae0a4200bc35f21ce3b9c071824906be0ef477184b5064a11f402683df088e08147758e110a2612242458ee71dc612d41af8249075a0ef404580e31c2201040a18c8109da032440e881b1d7a41543b3882d20be0fe425781190a7e17ec2ff85fd0c06005c06084d31d1600447b886531d9e3b7c18282c304dd081623e81430b3e16a42d08ebd1dd200fc0e084b10566081474481490a910c967738ee3096a0d7c12483ad1c22010428f424986be3b9c708804102863b9424082491a2a0c9420686c4864b0d7c0a18e1100823b9c7728481049234546e690e71dc50926218857a8257148c0aa410d811638440208143052615ec23e8f8d096215040d88e88819312d47088041082e147c2408ee508fa038c0a185a905e6207c3c981e3046e06b474484b11dd1003668a81431da634a439440099e2a013c24d83bd07ca0c942218ee7011638ac6728143090a3ba42d084b7019200347c6810d0a560e4c004807102562852064cee90d2a38440a185410a121e54887855904921b1c0c98e4f01921d62242c49b077a12c4742922288873c5424d804f077a) (ReplayFast.packedGroup 6 0x3a4020404780123b9477191e5100e1d2c00b80151d7a05fc0068da5000238440a1917900830b7468a401780023b8c00a8ebd00123b94708814300823b9c0238fa71a2a106c01d80e9002d011e0208ee7002a3af400081bd1dc600247728c7f0b3e011c0a481851b4a038c2408f91081a0a2a023c0411dce00247728ee30976345420d80188083000477180151d7a00247728e110286011c2d78ee900960524020404b80123b94708814323321e64744854500ad011e00a8ebd000200247728ee31c22050c7d380419a2a14ec0828da4803300247728e11028600ec07483e300d23b843a5882309ce11f42408e2b1b49000600c80011c9e00247728ee3009647940208ee91c22092420e8ee113b23baa020cee300123b9472780010096014c3b5880b059615043b887e720c6407c8f280151d7a0704023805d1d9e010403987111dbe01bc744817907fe0074018834f0d4501be15f837d035e3b42020c17f008201bc744404182fe005475e8e11010e064c3358da51da60104070809680df005475e81c100ba3b3c70880f31fb60b8a023cee300123b941da84bb1c9e000402583fb00a61dac405845f0b8a0b2c3b887e723ca006470880f300b2020c6408eed11ce1a743048655008e1cb4107806f0a863a22039c015012a3af2037c05900123b940418e1101e60ed4023872d0412005475e81c10976202c22f865305961504206806f1dbe06d40398091012b3bdc20b8ee681233844023876520c6005475e814302fe064c08c8da504420272039c37d06ce0cbc687817b003a0792037c343231d014e0048ee51dc6393c00083b5097638440798059002a3af4041814318fe3894711912722ca06947748e891dbe011c01c845f101a1cbc104820d1d9e01ac7b7862d05a60d0c7ac839107160e542cb817b11f60a840cc4039810e185c00a8ebd001231fc32980388097384407980091dca0ed425d80151d7a050c63f87ff1006202c7df845f1c46449c8b286531dd23a2476f80870c2e00e6473806b1ede0d0c1ca82868033393c77180091dca38440a18d15007600e400c91e48073345420f8ee2804300547cf8ebc800300041af40199006201c7df874b01663892000ce4f00023b9c23e8ee3002a3af400c8da500423454222852b006f16bc8b0402180123b940a1853a8033393c0008ee700123b9477184bb002a3af4708814318fe495c0c98e89035e00647698f871a2a00ec073841f00d20fcc3a04019a4ae013c155400188fa384407980091dca3b8c1da8059002a3af40418143090211fc6d28ee1009e38ac6728e4102fe3a240d7801901de3b4c14e8ecf000208347934019835e38440798ee3002a3af40048ee500321dac822901f085e058c15985451dd2070430e84d91dda0aec1608ed3053a3b3a00cc1af1c22050c7124015828600540d680191dce043407685a51b4a00dc770803908fa38ac0bf81e30f2201cc00c8ee7006e3b8401c802100123b941dd858e807300640868da5004200e4029884c8073005400c8ee70b4a03b40048ee5097a06b40418e11028600e482b90ab202e417c0bf81811d1201cc00c80371dc23b9c07680091dca005425e81ad010638440a183bb009636b4727404b803204346d280371dc2013c0538289010a03ec84c8c8d006a05d41978343041242847674039803204346d280371dc2013c010804b00e601bc77682bb00723b4a039c0191dce3b8c20b80091dca0ed482a8019095e3b9a037c3bb2296090c210404b8032005477385a501da0024772881d1f5100e61598019021a369401b8ee1009e31fc16382c11dbe3b3c399829d094a08fc17d4037804200640868da5002a3b9c2d280091dca050c1f1884c804338442cd80391dc6103400c810d1b4a005477385a5035a384421d8d15004201bc01b4039881a00640868da5002a3b9c2d280ed035a00247728143076a00e477084af100641543c9881d024e410201cc0091dca0ed400a80191dce169407684bd08fe139c40e9055095d00de0bf8e2a80330d7c00a81ad1c22050c00c804b1c9e04cc8228fbf0f221d1c01b82b3016a07841be8f871a2a00e409f4037802a012c7278e1101e600dc20680091dca12f40d6808302864044072858c809700647c38d1500963a2404381c301ca014c0048ee5002a12f40d680830286168c064857309ad012e68a80e51c22014c00c80091dca005425e81ad0106050c2a283a3050a40a483591170f1a0acc0f0837d00730b842b54037803200540d68e110b46162c010c03b089641c44d740199c2205fc0c492571b4900560e880091dca38447748015097612cc25f8ee31dce3bb401080191a2a00ec2258741206e148c2ec401983a23ba40048ee5002a12ec77184b31dce00641af4021881a0cdc68a80191dc210a47758e5f0a4600840aa8076803304ac03940159dd2074400a8eed006e0cdc68a80191dce04340d38da4803300547768037066e345400c8f871dc1006600a8eed006e0cdc68a8ee900123b942088ee3012236942918018806f005477680391dbe06ac77480091dca020c708804b1a2a00ec072844b02521d0c3a382b90586418c3c98ed300ba00dc0968da50b520a74773851921da3b82025c0151dda00e476f8ee903a2384406f80eb00960b0c02e81cb02aa17247088ee9002a3bb401c8edf01be03ac02582c300ba)) (q (ReplayFast.packedGroup 6 0x33d419180b702521c943748f290892390c070412b9c36000c70b82631c2903861158a0f0a66309a05bc12911ca192411585fb19ea0c8c5078ba3022208e405b812b01c102de67a838f047602dc09fc1451bf5038660489890a5a3afc85f80e118361a6c2ba8c370a060daa096d17b028d0386392923b1d7e3224070412b8e4a1b5c639412999ea0c8c6098b730a66275a093c6010856107c77840ef865a03ba091c4c504ba227a08ecd0104a233f208cc2cf076d043650689ab090e2782082c3032076228207fc35909d503ee36e887f13be1b9207ac749217d03ce115809c81df34a404e40e18d5e036a06fc6ff07110276070809d0f562bf204ec0ef01c2037c564827b1e422bcc318864715622bdc2e086df013a03ec51580f501e503ee55180e115de07748e687c10fda0e0c1ad850515ce1bcc27040f581c2018437a846315ba0db419a40df81be03842998aee81e705dc55f40ef81c22bbc076c52f046101be0378f1e81d7048416d40e980ae2dfa073c70107fd03962b8859481c70454281815d075e2c6c5db40e191f216aa06fcf23138503762b68295052e457204ec27b15e61c741be833501ba1bd43788abf013a2be206ec27b15e61c747f98af71e4218c418a8adc80df47e47a7904f02c23b0403740c9985a2e7a05bc38f0476342c0a08cd6816b1aa4926855f04e6099a059c4e9031902767d1854f05f9026e4b285f4807f00fc0e783b0812f14dc5074095934a17aa048c35509d5021e3908da080e716248ad406f86ea1b5c2c48f4f00de01cc83e80ff0062397c29240738a562cdc30c8e9c80df1c8c5b883a680db15f43f2822511b501a60ae84e280cf0dbc6cb40638bfe08a2010c2ad004101760fa8997023a036a02ccb4f04722a8a02bc491125216aa029c8330fb20cea027c6e1009201c2025c3710e42116a023c491008e2df4494871f1e9e248c1bc837701b5011e2488653007a194c02580470db20d3c39382e908b20f0c5b785630a061bcc4448fe512b1012e027804b16fa1bc402087b701822da42b782b6809f012c5be86f100821edc0608b690ade2174847404b808e1a3436c84910e3e0bac2c2851116f6012c495835115462d745ab842d169d012e248871f0b0a144442e804116d215bc0b2804b16ae1bd43da908e8097011c36c84910ba2104c18b897c8083057c02386930db2012c01e80411259012e023803d08ca00f449480410a6209345b9404796ee14d4118804b16f6436c5bb8f330a6a08c40258b7b0b8221f44258063008d012e201853116e6012c5b785090b01012e5bb853116e63ccc42e82330dca2da40f9887f08c1011e1198b6880831c7c248403b825e03f444340398472000200ad0e9002900de1ac80a5082a16d2014c69112b900864e589d5044a26fa00cc33508a5005e8b38c2e802b1c8417c866f216500363908ea28013011418840058fc64292000c00100123ba2000c51d1dc200040028437002e0812004c0151d7a003423e851d1dc2000400284371dce002477284811b4a013c0a180171a2a03a47208e8908723bac1c384b30382135406d852305661522006c143002e3454002840d1c2200ec000851d1dc210dc77380e900d21d2c411800924023b92002c0171a2a019c002800d00423b9c0048ee500020eec00b8d150862006477485a10b1e2f7a00cc0211dce005c68a8431000a00041dd80091dca050c29181570b1e27c2002c0171a2a008477380e900123b94000802904863bb425f83bb1c2200ec00a8ebd028611f421880690e96208c16b84e71da6168477481c10a4613548c481570c4a00142aa400d806e008401480151d7a0024708879900323694255800d0bde05fc0c383d701363a2200cc0370b3e008477380091dca000401482431dda12fc00a8ebd1c2231fc252801902fe06640c985b11d1211d477440198b3e005c68a8431003100de0108ee700020eec0048ee51e3e163c1ee8071181d008600084c909f231fc00080471b4a13240048ee50052090c77684bf002a3af4708847d093e008472785230a423ba42ab84fd0b3e3e2c01b8e89032a426201bc0f5030e11ca010c001008e369426480091dca00a41218eed097e00dc0108ee8806f005c68a80dd1c2200ec0a181b703663894744876b030e4952014c0171a2a000477580291dce3e240208e4f008e369421a8e1101e63bac1c380171a2a005475e800902860a4c3a0903720da449c8b281b71d123b7c77486170c2a00dc01c81df000a2b4a023c4a1077101060008f8909923bac1c38e11002e345401d80151d7a00247728083028606f429184351b8e3ba415984bd00823b7c0dc871b0c823b4c0ef80e710e1010600084c91dd60e1c00b80151d7a0024091862d0c4218a447381df0bae2b4a014ceeb1c22005c68a803b000200247728143096603a421980690e96208c0148e4f0a460cf427640298286005c68a8eeb0866384401d80e900d21d0481b906f09ba0e1c00080151d7a046c7129127036e3a2477484d5084e055c01440178002439c1af4001802a3af470880010082005c0a485c8802f3b8c68a841f1c2200ec00b817f00123b9477183b500b2005475e8083028614e48f280b71b4a201c3b281930e963a2403680f50e5a087c08c40418082005475e8001081a0a2c20d4041802e005475e817f001a36947738001008e) (q (ReplayFast.packedGroup 6 0x20c46088c71cd620e43c588a880d701ac4cc801101ea15dc45a891316e639c40ee87890fe23ad4282407b9fbe4732035c93900d601fc03e91cd0f8e1e24168406b802222e418189990e3a004428285930b221ba41ad83a10d363a1c31888ad02360fa430c898d0dbe08e418f88550c2100464cc80f5021a00441a9812a802304bc03d807f01021c74053918300d602ec85f915b02263a640088e7704da01fc040828d1d2e16944bd41138ce2151a05dc0a7025e01ac05d826d230601fc040859312e63a4c28c8de88177460c38e85470ce23c040e6862280d7029c38e812f0dae02ec2a3867122b63c04035921c8177029c09b91830e3a1b5c05d80b900fa020409a8553038e15440be8d7302260f4436a8d750ca643ec3368003032a36c46c9844f026504d685f91b7038a0dea053c71d025e1b5c0538135027601fc04180811d2a0b4c133808300fe020474a812f02761d6c10d874f1d1a1c742a380a70dae1c443338eb303320bdc7408e9f04a2168c474413b825e029c38e86d700fe020c0408f0102763a54754874f0a8e199c3bb8e8d03320bdc7408e9f04a20dfc46e413b825e029c09bc71d0dae04d60cb870900c22642053c71d0dae020c03e80811b5e10642a380a7217e3c042a886670eee1132053c07d010602046d784190eb600bc053412f86b204ae36b80610e3a264438441299e1a09e4185834906f20252086c07b0b55041e735882f05a103d6010899881e30b14348801880ef0cac1038077026a076c4f689a31e322682073c0211b810356022872120b60dc42c9917b04d21d22063c6a304ea0d2205bcbe301b502b601a8665248502a65658a2d03ba2bc2053cca5232d025e5ed8c3321262a1203cc99701b501be4bc91a709d245aa002c13b0d4a0014357874880cf03e43ce405b80420ca2028d1f31d420aa2010c09d004204a4010822b0e4a1ba43218647046233d419180968043016c03387251e521ba40378cf50646039c010919900a21ea47248449088201e403387250dd20144220844919ea0c8c72487a900424664073806f00b63ca4056407980f2000a028ccf5064600848cc80e700a201bc02d80670e4a3ca436b82ef0152048c1c690cf13a604bc017801d006203c428680fd23361b5405b85e1020e194c10880c71126029c41a40c784a6334a054ccf50646008402d80e700a2051c392804501520e3417a80f4816f379c70680b7066627b205bc13f19ad016602c8b7a81530ea406a907c8043039c67a806f0646016c39280670dd23ca420680c7026e275c01082890152000c15380b7087210f41158a0d13c208e466b8e15084a386a05bc137016e08ac08640a9808a02a415290c0820f094c66c4021826e0082063c0e719ea01bc191805b0e4a019c3748f290f5239242248441000602dc056807980f2285a056c00305120a9c09580ad018e08e452940e799ea01bc19180670e4a1ba40738441099a070408340e780b633d41ce80e68153048c127824b054e44fc00f80a8820f162410040e78766048a06ac02f0496048a028c06f00b6014403340c794f608ac52440ad989625d4131818280f3312c4ba81831ca20082028ccf5015a0d3c39286e906461b5c1b8905b00f229942828f0101ce0d240288f24816f466410e852a80a31b4c368830b06120fbc220843907fa048c355800700a102b61278f4704760ad203cc0450e4a0dc4172850504d21d7202dc06f00b5019e037806700b733d4191805a80cf0ecc03780b700ce02b467a832300f2048c1cb839d071a031c1f785010da6142406a852b026e15d464289d707b20d1c4f683af028503560918cf5072e1c943748323025e035432688af05f1031e39286d7003a02a40538697054502b639286e90c9a33d41918079015a0e341ce83970e4a1b5c083869505ea0abc0a0923b018d050601791fd01fa26a48cc85d10505041e67a832300f202b41ce87250dd21b5c86780c7135217b41cf40c787de04bc2848361026e20d41ec40ad99ea0c8c03c812280cf33d4191807919ea02b4033804519ea1c9437480670e4a22bc326406786461c9436b80c7025e041c06b840b00ce0722063c031081643a409140ad99ea02b40638136815b33d405680c7873a048a056ccf50646275c03780b707b205041f386d7015a055c018850b080a031c2938301061e1f1c3c48149011a0584091834f071a05120b0c15b038e063c0bc847b00c1052667a832307b208c40a48161038e05e423d84fc82c323cc4ba41578dae33d4191814107b202b41a7840b2312249406b852707420d841a3838d024502b61f380ad011a07242838149918612a447b4145868e2984492829d0fd502b64eb89ed210e1f1c3c481c90816462405683a100c2063c0ae8143940a08e44ee41418e4a0c7205bc0b702823e2467a8323234a335c70d84310461050667a8323234a335c70b841f046102de67a832300f208c470a842b19ad01be03780b680cf433c033406f8e4a3fcc03787251fe608c467a83230a5e14dc50440b7816e33d41918141046214dc508414182821c94794822b186905065bd81298e4a3fcc67a8231064614dc4eb40b7816e04a40a182250281050e2fd87250dd21eec326414199ea0c8c4e68537046102de09480b711ca192411283351675038618186df0f96214488e83210c1e140408d87d2816f) (ReplayFast.packedGroup 6 0x2df44a2896d13061b6c18285030075002e34880b48013007400f800b007a00cc02b86e1004a0024193803f14a229ec52e8a25085a089401c8a57147208ec12582151d4900fe298811517322ba48758c2480670094019401f809e002601f86d90b9e007435489770d1a273c7858935077e002413f80b90d55002601f801d0d52273c49a805b0012009436c803d00161b843a782ff064e007c3ad82810eaa3e6429181551365007e00f91f5043245243aa852101863e5c0774009803a1aa41c9803f0b9e02c40a5805b001600944e782650dc200f43468f0b12ee1b6404d832703ce01142d9803501fa040407b85f70192126c00482df1f36054403b405b8d5208b201fc03d007e01742fc403f81e20072012c03f00b6019c00e808f00323a6c2038019003a181446485d10db206ec01284690d55019e01f807d00b70d4c00e869104f20abc024c353010a027c094816d02d2025201fc05b007a012407a803e80b70064024c05b0dc2007403885bf0091016e02d806709d201c2033c05b007a07e448e803f807a07e400586e1003a1b8c4998aa50dba03c43cb803f0dca220c3f985310e62255202dc019007a00742e8802517d900fe0fc8061126d00f601f88cd007a15dc041403d807e217400e839b0de6158c01e805b0c0e423c43a890c80b71b6434685bc807f0a6400e403d80160f2a01dc56311a50076005803c802f021c1b88a65249e0d3c00b87211d5601fc00e8079020d0076390837114ca074c01081fc802f005c39086a90e2a0e3c1c5837112ee14442eb8997007e034200bc01d0042005c01d863500161c84650809108d900ee010801d0c95005e1c78ebf07320e3c02d81f1025a2692005c00b0e0e005a016cffd0ef9005e005802d00ce228c0578bed001600b403388a3015e031c01d89f308ca235c03680c1101214c400b40af8e420fac3e885891e9e0e2c2dd40678076002c01684650db2033a02ec40d17d900ee005801d91920012005c72103fe031c01d800b003a03e403080d3018214f449b401d803a0d5c390802d21f607ac002400b80760074033805d003a1c8445d800b015719f403fc71709b21c5202ec01d00760174033c1f700cd01761b8835b01f200741ab8721117619bc02e80c1021e20fc372887d00ae02bc5e1405d81fe2694364871309a200a201dc01d01560074081802c803b03dc06380fb0076038c34782c5003a03e4432840d00fe1bcc07c883f0dc2043200ec03b003a03ec34882c511be001201dc03b01f2031c432805d01f61c8406c875d06ea0d6c07c883f0182031c206807f0de620243728fc30662232c43d83030f960c7c08d80b681b3036406383731d7e218c12b80f9107e0304206807f0de604241aa88090cfe0aa2084c0c10a7a423a01dc05d0e3203ec47a88590b122f8c2118cef0075017600e80fb02261624201852b02121624204805d0b6d044e063811301f221941ba80fb0e42043c07c89970182031c206807f0de61b8c36e908f0cbe036a089c72124761c8438a811306aa1acc14f8d1c822714f400e87210e2a1ac406088a3018e03ec206807f0de61b843e8806102e6127200ec0c70e420d3c1b880d50226265c82d87150d52007412a411381aa031c07d840d00fe1bcc3708ec101f220fc432810d8c6a1da484741078e4209a431f40fb81f6038e07c80c70e4229f460d80571d82038c5e140fb81f21b8449940c78b26031a07ac6f50671031e3908717214a0644462866e8153031c05440ef82a603ba064c9d91e0a0e02063cc3b019208e45c381dd14a902f62c480bb8982413a05cd04300e102c68e2807081471c841a7905b04aa0dc435f80a104d200762ce8179225a0072007c00f1e4d02662b390691fca057426f8e72810302640408c14813314bc03fc083184608c403f827b1835020e4b885310b563052040c9710b5501fe0798b6e80fb01c400c407b806e1cfc3984047860e0262020c411046100961fb8070803b05ec0bc801d018d004611e8c76801f027407a8011004a21f4176898d001e157c02382251211003e4a38927010202f449c80111e32009443e86dd0dca1f348e382590162003c05c804121b608bc7e540418102004405e89391eba1f6407d802510fa1b743728f190f9a471c12c88ea804b0094041807f106239ac03e88130fae03d400880f70176041c020402580fa03d4051802500f501f607a8011021a204c03e8107120e3bfc49340a78d1e119c09c867480832584186893f1cde2452012c0f5017a0df401280410446029a020c041002101f64c3807d045e089c46a407d920223f4041807f106239ac48287d70f0a03d403e8e6f05a223fc04788b0821b01c4418807f010639ac0af896e817703d4008807101ee25ac18680ba81eb004405e837d007902f6008895101f202f449c86dd0dca261c4ef8010817b254405e80f4820f020c03e86870925029e3eb878500fe01f473780a68177247c737894280f720c43eb807f010601ec73780ba81eb004407c8986817b21f43c289271d62004403f807d00e213a416888ce817739ac4a0407b80fe020c03d40a785a222f203dce6b123101ae112809c80230434035801101ea01fc041807d00f6246448988b516e6140c0ee80bc80f7029c035807f00fa0b4405d878700f624c205dc07f010601f408340a7821a01ac00880f500fe)))) (q (q (ReplayFast.packedGroup 6 0x13c184879f0c9e062c2fb401f800e0d4c02680a1002e11540158347004e007a015c353000e013403085030056028413f8f590de621dc41b815b0a9615d438d919f16662692015c01708aa001c1a9804d0142187c0124017802e001c28186f306a6013403080a110ee20dc2a6815b06920d2c3688677004f1c3401e4017800e1bcc1a9804d00c2028400b80310bba0064013886f102a01dc2fb80c30792123c04a402784fe022432b81668033001c00c4017800e140c1a9804d00c21bcc43b88370a9a056c04480a1002e199458a81670049007e7858024802f0d4c0268061000e140c3798877106e15340ad834706b6047c2ba905b0de601e404d806110be1fb47e9809c802700340038353009a02848fb80891d1619cc38d8379067e016c4d884ad021203348639039162a059c32582f0801b001c00c800706a60134050924d04fe1aa418c800d126a004c00f8dda80270efc05085d7019a23b446b803f09fa4092003c01306e20ddc0038017068613c200bc00706a602940d0400780260dc4015835b000e009c00b802d81f20192015c58900560d4c68382128057004c1b8835b004e001c1a9801701f20204086807501ee022c0569039162a07ba00bc009012a026c03080870de21a0425185a32121004e009905b002e0bd453187488027004c1388a6300561d2438d402b802609940038009004e1a6c2e186811e9e01843304013800e0024013868106a60d240ad80f90056004c37f80e680271c5c2ba80128057314c3d28353068a1b441a48007004e0bf432982cf0e360c9c92980cf0c6a192c73d8f0700c5009e016807e800f1a5401d832706a603ec07e80cb0d2a01342748091004e01fc00380d7024a0aa41588265013e00ac0678663012900ae274869500561acc15e91591269001e1a9869501be001c15840df8d2a03ec07e811d004e13a408783530196013404f84fb01b605a41bc86590ba60f4c06181131e71001e1a9869501f603f408e872b004e13a4026807f00de0b7c003812106b6037a090c0910de23dfc04d40df81be1c5a08ec353009a47dc1bb82a9059e1c6a01cc03900f9032e34a80cb046a416c17e40fd8aea009c03f84a309d2025207dc35301f222bc08e80fb01fa1c3c531834904e2036a08ec0f906a6043403a808101161b3c1e28695015a046e58a85f6821b03e408640cd81ae033412341198012027411580e882273cfc2a28ea68213131c25640918ac21594048402f820e0b540848071005e484a087c54108ed02062ac8080821b156c04041098aba0202083c46b0101040e2378080820305ac04040ff88e2020207ec599010103ee2cb808081f305c404040f78a1e020205cc5090101028e76080a280ab1b7c7f3400f80aa003a059c8c901650036354800c803f191427f80c30172007a07ac571011d03c62c9808081df1a5c02640e786a20aa2071c16f010100260048c388153002405440dd8012285204bc009012d0366004831a81a7002428b40d1801213d2067c009187503260048d08818f002481940c58012257a061c0090591030600488e2817b002449740bb8012240a05cc009081d02de0048400816b002418940b1801245aa057c0091f6102ae004899a813700245ed40958012303a048c0091809023e0048a84810f0024619408580122f22041c009234d01be004806e80ff002461e407d80122eaa03cc009168901de34983d50ba501d6887808080e71a5c1a88e5480e3155c04040438df2010c84987890fe203741c2406d90be1bec3f687dd08f101967428080809304545db402d8092019200dd04f00da08c4790801b01ce0484038802105fe01cc098907b0aee1c8c2cf85891dde3d3c266852b03ae031405d89bd029a0cbc876809d1372048c03a841f08a20474016823680e7006c790824300e5006e00d806d80e23c84324801880670754584822b1675006e7a7801b0e46413c38885b8803702f4118801b1e4241ec038813d0cb616bc73f915b02421bb4036809c803741ec00d814f006616aa00dcf211c6e3e8400d85aa80e301c408c802105f901c645285aa80db049c12883e080cf15dc0404003800603fa02ec00309d5016e00183c680af000c2e6404f80060762026c00305d500fe00186aa807b000c4ad403b80063f12019c01b1f9d007e193819a803b0f341184015842e000e0ac80030012318400f86cb003a1104813801f002a1b6438286d70e061ea401d401d8e060054382803305620072019c0330f52007a019c0030012318400f80150db21c1437e86d70e061b2c0a68c5f03f6097c57a85e714f2318a001c01f002a1c143818515003e3c1400f8c61007a053401980090e0a068c01f8159002a317c14a8002807f08c400f86d90dae1b2c59e8365079a318c02690e50a5100f6004801f002a1b6438286d70e06317401dc2b108d900ce6308203003f007c04e803304ba136a019c015188a094c63e4025983203a200fc0150e0a1c0c448801d8db2006200ac01f03d6005400e82f50dfa13ca00ac01f03d6005200fcefd003a1bf48da82fc803b1b6436b864b0db21b5c31a801f19420e3437e923b003e00240128ca1071a007437e80aa804b1b6436b846c803f1b6436b8635192d007636c86c90d9a1c1436b87030112022c06580cd070e36348cf867b187e324465a86b5119632ec32e898b132a) (q (ReplayFast.packedGroup 5 0x64281815d01321e0c14d818e802303a42748010802b1c7c00a4019817200ba009c0f1017209140324001813a004c074822b00121c1c000401381d200460358078800300442cf80e90002036400186f50df61fcc44490690136004c07980088027004c03c804500021a54925807c8027000423c807c802302ac2d5808680030004007c00501090006000808500fe000c00380e90de2007a000c0010de602140018691001a03a400980f50df61fcc0478011013500060338691001e021400683510abe09e402886350c96004c193800101523b1c7cd82a880271a4401d4003817a020c0608003001f008c0424003818219fc01d80e9060a0cbc04d8013061e1f043f6800303a202dc1c140038032000c04180bd018202ac00740198006019c074808f016a0d340ad80648027000c0608083017a03a40558013018e003e1ac800e8027020c06080bd0ba2000c00c80e90156031c088801301b900660818028802707b433489c1121d003e02f81a301c604044e0809f1e160e4c07f80348007000c074867f001e03041ac804d010e14cc06e8083017a001c04283051fbe014c0ad8012801f000c3e388290f121efc28180950182020c05e80c501d21be433f808f01a2026428d8085015e1234025804d012d000e0608083017a03a4007871f0006023c01180690109003e060801906b2003a00cc0c1010602f4074808f0e0e02d401183c10109003e0748019010a0c140438503010602f406086f70a660c3c06e81170216004c0ad80530f9e03b42e580cf013a01f436f80550472087c43383630642171c0074013817a020c06085d10cfe06740f68013138219da00cc019000e028200fc0f500fa03445984005800a006444a80a0800b03a40638079011e01f41818005013600b404380b50086007a016c0ab0b55001605580050145007e08a80f518ee454c37986f1017203c4032807100fe056c08382d101260252009c26506b2013404382890026021407480ab0df201bc1398277000a026c00f807b0179007e3a4801f00ca02e408080710206036a00fc5d10a0614cc06e802d02b639cc3ed88370a9a115418c801f0ce900b63a485d106b2046c016866900bd00b6066819f228e00d200cc0190d1a0032015c07f0de22cc403e402780d2023a00fc0cf064e03ac01c809c802f001c3478b048027001c03c400d805a001c1a9804d0142003405580bb018200f400b870d0e1e476c785827f1eb2004a00bc353009a02842e8801716660d148fb827f003e029c06d40178612005c00fc3d507b6096a00bc353009a0a3c050400d80320d4c0268017003e003400380a108aa1b4433d80890da6) (ReplayFast.packedGroup 4 0x245ab400580560e92001c01d0bc600a432686310002000c03080048037005c014400d804622aa005c0250019000600d800080070004001800a80570db400040299e420002013cf0100010096373800080471c7400040218006297a00fc00317b100663218000802f191c00040158c920002009c00317a5004613d8000801f000c5ae400da0f60002004c00100060d4438e82790d22153c3954007808a0172002c4ef16f9000e0108001800e0004001800901aa0012001c0e9010a003404786f500060da2006c0850dea00b4030800100061bec3ee800d006e03a2006c02500220002003c0e9001a0a2400380f50006031c84f9153010a02bc00080ef01a6025c16f808d068200aa006c0e9000e031c07a8003213e003a004c0170019001e00480070009002604280e90006000404d807d0026005400480bf0191005603e809b000213a403c86f500d9004e030856300cd000e001811901d2007c008808f018e004c2818015010a05741e083af009202d42ba835b1cfd005600985030032004406386f70166005403f808700fa22843df80ed11ae21cc06740138032007c00880c7011e1be40098085002a02d4032815b1fc201f2009c32f002500660088005016202142e880270031007e008808f0df203a40688057000a01e405880850ba2))) (q (ReplayFast.packedGroup 3 0xd6c42980270d36183430886c300820392009c023005218c40bf8003022a0274005800517461b7c11c91cd020a1f141ad835d10a6009c34d826b186e0b945e1400f81da004a005c09d000608940054009800200145d180091739002e000800516762cd4004c01101d900160798003813a000c000802916e62ddc00a80ec8007000c2f180328007000403080290006002c31884ef000e2df2001c0290006005c2f18005079e2da40048b7d1f861bc40008b7300c200a4318800f169e292c5bd886f18da214c1ad826b0d36009a004c00116e6003c02c8b4f14962dec36f81dd00120b7c039804716ad00265a7800f07da) (q (ReplayFast.packedGroup 2 0x1c0088897001d0026004800d013a00a43188011000e000c00a8020801b001400f8007801600340008013000a29f40028003013a002c5d1802b005218c40308239000e39a461b86f10b8a038444440078046001a009c003013a004c014863100220054008800101da2e7200ac1150dbe08e48e681050f8a) (ReplayFast.packedGroup 1 0x2006c0038003000a30d2001c0110003000400180290032001c0768c2a80070274001822b000203b46134007800a001c00f800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35246 : (runProg 6 (evenMask 217) (s35246,get4 s35246 0) p35246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h18 h28 h30 h42 h44 h56 h64 h72 h74 h84 h90 h91 h107 h108 h110 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u72 72),Z4854,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1797,Z5734,Z1797,Z1797⟩,⟨Z2620,(R (R Z7072 u28 28) u74 74),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z5048 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1928,(R Z6411 u28 28),Z1928,Z1928⟩,⟨(R u62 Z2777 62),Z7301,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4211,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5195 u90 90),Z1235,Z1235⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,⟨(R u126 Z3203 126),(R Z7643 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4676,Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5427 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z6921,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z869 18),(R Z4913 u84 84),(R u18 Z869 18),(R u18 Z869 18)⟩,⟨Z1828,Z5833,Z1828,Z1828⟩,⟨Z2652,(R Z7117 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z291,(R Z3988 u90 90),Z291,Z291⟩,⟨Z1112,(R (R Z5081 u84 84) u90 90),Z1112,Z1112⟩,⟨Z1963,(R Z6562 u28 28),Z1963,Z1963⟩,⟨(R Z2848 u56 56),Z7352,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z514,(R Z4292 u90 90),Z514,Z514⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2230 107),Z6818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7707,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z4736 u91 91),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1651,(R Z5494 u91 91),Z1651,Z1651⟩,⟨(R u44 Z2459 44),Z6959,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z4941 u90 90),Z942,Z942⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R Z2689 u56 56),Z7176,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5120 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),Z7428,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4391,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1485,(R (R Z5307 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2295,Z6861,Z2295,Z2295⟩,⟨Z3351,(R Z7761 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),(R Z4764 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5573,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z7003,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u18 Z986 18),Z4995,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1895,(R (R Z6130 u28 28) u74 74),Z1895,Z1895⟩,⟨Z2741,Z7240,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1187,(R Z5165 u84 84),Z1187,Z1187⟩,⟨Z2032,(R Z6742 u74 74),Z2032,Z2032⟩,⟨Z3071,(R Z7589 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z620,Z4523,Z620,Z620⟩,⟨Z1559,(R Z5357 u90 90),Z1559,Z1559⟩,⟨(R u62 Z2351 62),(R Z6892 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨Z779,(R Z4807 u91 91),Z779,Z779⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,⟨Z2556,(R Z7051 u74 74),Z2556,Z2556⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z4886 u56 56) u120 120),Z811,Z811⟩,⟨(R u107 Z1808 107),(R (R Z5740 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2630,(R Z7076 u74 74),Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5059 u84 84),Z1076,Z1076⟩,⟨Z1939,Z6431,Z1939,Z1939⟩,⟨(R u62 Z2790 62),(R Z7322 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z446,(R (R Z4243 u56 56) u120 120),Z446,Z446⟩,⟨(R u121 Z1279 121),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6778,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7661,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z663,(R (R Z4684 u56 56) u120 120),Z663,Z663⟩,⟨Z1634,(R Z5447 u91 91),Z1634,Z1634⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6925,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z878 18),(R Z4917 u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u44 Z1832 44),Z5841,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2661 u123 123),(R (R Z7131 u28 28) u74 74),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z295 u72 72),Z4036,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1124 u82 82),(R (R Z5091 u84 84) u91 91),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R Z1972 u110 110),Z6583,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 Z2862 127),Z7364,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5266,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6829 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3317,Z7722,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4744,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1656,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1656,Z1656⟩,⟨(R u44 Z2472 44),Z6966,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3517⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3763,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z966 u84 84),(R Z4947 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1863,(R Z5991 u28 28),Z1863,Z1863⟩,⟨Z2706,(R Z7192 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z324 71),Z4092,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z6720,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7455,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z577,(R (R Z4412 u56 56) u120 120),Z577,Z577⟩,⟨(R Z1497 u125 125),(R (R Z5320 u90 90) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2316,Z6869,Z2316,Z2316⟩,⟨Z3357,Z7776,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z4777,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5584 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z7024,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3570⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1903,Z6191,Z1903,Z1903⟩,⟨Z2751,Z7247,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z341 7),(R Z4163 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1199,(R Z5172 u84 84),Z1199,Z1199⟩,⟨(R Z2053 u56 56),Z6749,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7594 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z628,Z4624,Z628,Z628⟩,⟨(R Z1578 u63 63),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z6896 u74 74),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,Z3422⟩,⟨⟨Z783,Z4819,Z783,Z783⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨(R u18 Z2579 18),(R Z7056 u74 74),(R u18 Z2579 18),(R u18 Z2579 18)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z4895 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1820 44),Z5817,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2638,(R (R Z7097 u28 28) u74 74),Z2638,Z2638⟩⟩,⟨⟨Z266,Z3877,Z266,Z266⟩,⟨(R u18 Z1082 18),(R Z5068 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1948,Z6486,Z1948,Z1948⟩,⟨(R u126 Z2807 126),Z7332,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4260 u90 90),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1352,(R Z5216 u91 91),Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3257 127),Z7676,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4711 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1640,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1640,Z1640⟩,⟨(R u107 Z2438 107),Z6933,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z885 18),(R Z4922 u91 91),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u44 Z1836 44),Z5848,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2666,(R Z7152 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z4055,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u82 82),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,⟨(R u127 Z2868 127),Z7383,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z546,(R Z4339 u91 91),Z546,Z546⟩,⟨Z1459,Z5293,Z1459,Z1459⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6837,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3322,(R Z7742 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4748 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5534,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,Z6981,Z2490,Z2490⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3784,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z971 18),(R Z4960 u91 91),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1869 u108 108),(R Z6031 u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7221,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4112 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5133 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6731 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7572,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4459 u56 56) u120 120),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u126 Z1535 126),(R Z5329 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6877,Z2334,Z2334⟩,⟨Z3375,Z7798,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4791 u90 90),Z758,Z758⟩,⟨Z1735,Z5632,Z1735,Z1735⟩,⟨(R u121 Z2538 121),(R Z7040 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3835,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1051,(R (R Z5033 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1914,Z6270,Z1914,Z1914⟩,⟨Z2761,Z7272,Z2761,Z2761⟩⟩,⟨⟨Z387,(R Z4176 u84 84),Z387,Z387⟩,⟨(R Z1207 u56 56),(R Z5176 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2058,(R Z6754 u28 28),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7605,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,(R (R Z4640 u56 56) u120 120),Z635,Z635⟩,⟨(R u127 Z1583 127),(R Z5397 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6901,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,Z3428⟩,⟨⟨Z790,Z4838,Z790,Z790⟩,⟨Z1777,(R (R Z5695 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2607,(R Z7060 u74 74),Z2607,Z2607⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4905 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5824,Z1824,Z1824⟩,⟨Z2645,(R Z7101 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z270,(R Z3903 u84 84),Z270,Z270⟩,⟨Z1092,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1092,Z1092⟩,⟨Z1954,(R Z6538 u28 28),Z1954,Z1954⟩,⟨(R Z2821 u120 120),Z7340,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z461,(R Z4283 u90 90),Z461,Z461⟩,⟨Z1360,(R (R Z5244 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6811,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7695 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z692,(R (R Z4723 u56 56) u120 120),Z692,Z692⟩,⟨Z1644,(R Z5488 u91 91),Z1644,Z1644⟩,⟨(R u127 Z2443 127),Z6938,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨Z1847,(R (R Z5860 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2680,(R Z7162 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z309 7),(R Z4063 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5108 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6682,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7391,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R (R Z4359 u56 56) u91 91) u120 120),Z551,Z551⟩,⟨(R Z1470 u30 30),Z5299,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6850,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3333,(R Z7754 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),(R Z4754 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1680,(R (R Z5563 u56 56) u120 120),Z1680,Z1680⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6992 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R (R Z4976 u56 56) u120 120),Z977,Z977⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨Z2729,Z7230,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4132 u84 84) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5141 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6736 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7583,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4487,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R u126 Z1546 126),(R Z5341 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6888 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,Z7822,Z3382,Z3382⟩⟩,⟨⟨Z771,(R Z4800 u91 91),Z771,Z771⟩,⟨Z1754,(R (R Z5640 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u121 Z2547 121),(R Z7044 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3854,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1058,Z5040,Z1058,Z1058⟩,⟨Z1922,Z6338,Z1922,Z1922⟩,⟨(R Z2769 u125 125),(R Z7297 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6763,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u62 Z3191 62),Z7620,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z647,(R (R Z4662 u56 56) u120 120),Z647,Z647⟩,⟨(R u127 Z1595 127),(R Z5406 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2423 u43 43),Z6911,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3443⟩,⟨⟨Z797,(R (R Z4846 u56 56) u120 120),Z797,Z797⟩,⟨(R Z1790 u43 43),(R (R Z5705 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2612 u82 82),(R Z7067 u74 74),(R Z2612 u82 82),(R Z2612 u82 82)⟩,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u72 72),Z4857,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u107 Z1799 107),(R (R Z5735 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2621,(R Z7073 u74 74),Z2621,Z2621⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z5051 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1930,Z6418,Z1930,Z1930⟩,⟨(R u62 Z2780 62),Z7302,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4212,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5197 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6771,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u126 Z3204 126),(R Z7646 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4680,Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,(R Z6922 u28 28),Z2429,Z2429⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z873 18),(R Z4914 u84 84),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u44 Z1829 44),(R (R Z5835 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2655,(R Z7122 u74 74),Z2655,Z2655⟩⟩,⟨⟨Z292,(R Z3992 u91 91),Z292,Z292⟩,⟨Z1116,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1116,Z1116⟩,⟨Z1966,(R Z6563 u28 28),Z1966,Z1966⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7353 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4294 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1439,Z5262,Z1439,Z1439⟩,⟨(R u107 Z2233 107),Z6823,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),Z7712,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z4738,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1652,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1652,Z1652⟩,⟨(R u44 Z2461 44),Z6960,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z943,(R Z4944 u90 90),Z943,Z943⟩,⟨Z1856,Z5978,Z1856,Z1856⟩,⟨Z2694,Z7177,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5121 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z7438,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u44 Z561 44),Z4399,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1487,Z5308,Z1487,Z1487⟩,⟨Z2304,Z6863,Z2304,Z2304⟩,⟨Z3352,(R Z7766 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5574 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z7010,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z989,Z4996,Z989,Z989⟩,⟨Z1897,(R Z6138 u74 74),Z1897,Z1897⟩,⟨Z2744,Z7242,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z338 7),(R Z4144 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z5167 u84 84),Z1193,Z1193⟩,⟨Z2035,(R Z6743 u74 74),Z2035,Z2035⟩,⟨(R u44 Z3079 44),(R Z7590 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨Z1565,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1565,Z1565⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z6893 u74 74),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3390⟩,⟨⟨Z780,(R Z4809 u91 91),Z780,Z780⟩,⟨(R Z1762 u106 106),(R (R Z5660 u56 56) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z7052 u74 74),Z2560,Z2560⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 (R u1 Z814 1) 18),Z4887,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1814,(R (R Z5747 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2632,(R Z7077 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u18 Z1077 18),(R Z5061 u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1940,Z6442,Z1940,Z1940⟩,⟨(R u62 Z2792 62),Z7324,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4244 u56 56) u120 120),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1280 121),(R Z5206 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u127 Z3245 127),Z7667,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z675 u30 30),Z4696,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1635,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1635,Z1635⟩,⟨(R u107 Z2434 107),Z6926,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z879 18),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u44 Z1833 44),(R (R Z5844 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2663 u123 123),(R Z7139 u74 74),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4038 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1125 u82 82),(R (R Z5095 u84 84) u91 91),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R Z1974 u110 110),Z6594,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2863,Z7371,Z2863,Z2863⟩⟩,⟨⟨(R u107 Z523 107),(R Z4308 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1445 u84 84) u91 91),Z5285,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6831,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3318,Z7726,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4745,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1658,Z1658⟩,⟨(R Z2478 u64 64),(R Z6972 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1865 u108 108),Z5998,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7196,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5125 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z6725,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7468,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z578,Z4440,Z578,Z578⟩,⟨(R Z1498 u125 125),(R (R Z5321 u90 90) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,Z6871,Z2318,Z2318⟩,⟨Z3359,Z7782,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z4778,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u42 Z1717 42),(R (R Z5595 u56 56) u120 120),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 Z2524 57),Z7026,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,⟨Z1046,(R (R Z5009 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1905,Z6215,Z1905,Z1905⟩,⟨Z2755,(R Z7251 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),(R Z4167 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R Z5173 u84 84),Z1203,Z1203⟩,⟨(R Z2054 u56 56),Z6751,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7595 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z629,Z4627,Z629,Z629⟩,⟨(R Z1579 u63 63),(R Z5390 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),(R Z6898 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨Z784,Z4821,Z784,Z784⟩,⟨Z1766,Z5689,Z1766,Z1766⟩,⟨(R Z2581 u58 58),(R Z7057 u74 74),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4898 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5819,Z1821,Z1821⟩,⟨Z2640,(R Z7098 u74 74),Z2640,Z2640⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨(R u18 Z1083 18),(R Z5069 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1949,(R Z6495 u28 28),Z1949,Z1949⟩,⟨(R u126 Z2815 126),Z7335,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z457,(R Z4263 u90 90),Z457,Z457⟩,⟨Z1353,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1353,Z1353⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6807,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7677,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z680,(R (R Z4712 u56 56) u120 120),Z680,Z680⟩,⟨Z1641,(R Z5482 u91 91),Z1641,Z1641⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6934,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u18 Z887 18),Z4924,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1837,(R (R Z5850 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2668,(R Z7158 u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5100 u84 84) u91 91),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z6646,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2869 127),Z7385,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z547,(R Z4340 u91 91),Z547,Z547⟩,⟨Z1461,Z5294,Z1461,Z1461⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6838,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3323,(R Z7748 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4749,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z5535,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2500,Z6984,Z2500,Z2500⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z973 18),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1870 u108 108),Z6038,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2719,Z7222,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z4116,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5134 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z6732 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z7578 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4460 u56 56) u120 120),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u126 Z1536 126),(R Z5333 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z6884 u74 74),Z2336,Z2336⟩,⟨Z3376,Z7801,Z3376,Z3376⟩⟩,⟨⟨Z761,(R Z4792 u90 90),Z761,Z761⟩,⟨Z1741,(R (R Z5635 u56 56) u120 120),Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z7041 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3837,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1053,Z5034,Z1053,Z1053⟩,⟨Z1919,(R Z6310 u28 28),Z1919,Z1919⟩,⟨Z2764,Z7278,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u56 56),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2061,Z6756,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7606,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,Z4644,Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2368 62),Z6904,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3430⟩,⟨⟨Z791,Z4842,Z791,Z791⟩,⟨(R Z1787 u43 43),Z5696,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2608 u82 82),(R Z7061 u74 74),(R Z2608 u82 82),(R Z2608 u82 82)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4907 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R (R Z5825 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2646,(R Z7102 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z271,Z3976,Z271,Z271⟩,⟨(R u18 Z1095 18),(R (R Z5074 u84 84) u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1957,(R Z6542 u28 28),Z1957,Z1957⟩,⟨Z2825,Z7342,Z2825,Z2825⟩⟩,⟨⟨Z493,(R Z4284 u90 90),Z493,Z493⟩,⟨Z1361,Z5251,Z1361,Z1361⟩,⟨(R (R u42 Z2161 42) u58 58),Z6812,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7699,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z4724 u56 56) u120 120),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1646,(R Z5489 u91 91),Z1646,Z1646⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6939,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R Z4934 u56 56) u120 120),Z935,Z935⟩,⟨Z1848,(R (R Z5866 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2681,(R Z7172 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z310 7),(R Z4064 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5109 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7412,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1472 u30 30),(R (R Z5300 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2259 44),Z6856,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3337,(R Z7756 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),(R Z4755 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u110 110),(R Z6993 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z4984,Z980,Z980⟩,⟨Z1885,(R Z6103 u74 74),Z1885,Z1885⟩,⟨Z2732,Z7232,Z2732,Z2732⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4136 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1175 71),(R Z5142 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z6737 u74 74),Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z7586,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4500,Z599,Z599⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6889 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,Z7825,Z3384,Z3384⟩⟩,⟨⟨Z773,(R Z4802 u91 91),Z773,Z773⟩,⟨Z1757,(R (R Z5650 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2548 121),(R Z7045 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1060,Z5042,Z1060,Z1060⟩,⟨Z1923,Z6342,Z1923,Z1923⟩,⟨(R Z2770 u125 125),Z7298,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4184 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5188 u84 84),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6764,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7622,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4663 u56 56) u120 120),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2425 u63 63),Z6917,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3445⟩,⟨⟨Z800,Z4847,Z800,Z800⟩,⟨(R Z1791 u43 43),Z5725,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R Z7069 u74 74),Z2613,Z2613⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u72 72),Z4878,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u107 Z1802 107),Z5736,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2623,(R Z7074 u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,(R (R Z5054 u56 56) u120 120),Z1073,Z1073⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z7320,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z436 u74 74),Z4223,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1242 57),(R Z5200 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6773,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 Z3206 126),(R Z7650 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z656,(R (R Z4682 u56 56) u120 120),Z656,Z656⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5429 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2430 127),Z6923,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z875 18),(R Z4915 u84 84),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1830,Z5838,Z1830,Z1830⟩,⟨Z2658,(R Z7123 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,⟨Z1118,(R (R Z5086 u84 84) u90 90),Z1118,Z1118⟩,⟨Z1969,Z6578,Z1969,Z1969⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7356 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5264,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6824,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3303 126),Z7718,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,Z4739,Z705,Z705⟩,⟨Z1654,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1654,Z1654⟩,⟨Z2463,(R Z6961 u28 28),Z2463,Z2463⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,(R Z4945 u90 90),Z956,Z956⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨Z2695,Z7182,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5122 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z6718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7447 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z564 44),Z4408,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1495 u125 125),(R (R Z5310 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,Z6864,Z2310,Z2310⟩,⟨Z3353,(R Z7768 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R Z4768 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z7016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩⟩,⟨⟨⟨Z158,Z3822,Z158,Z158⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1899,(R Z6146 u74 74),Z1899,Z1899⟩,⟨Z2748,Z7243,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z339 7),(R Z4148 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1194,(R Z5168 u84 84),Z1194,Z1194⟩,⟨Z2041,(R Z6747 u74 74),Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7591 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4540,Z623,Z623⟩,⟨Z1574,(R Z5361 u90 90),Z1574,Z1574⟩,⟨(R u62 Z2356 62),(R Z6894 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3413⟩,⟨⟨Z781,(R (R (R Z4810 u56 56) u91 91) u120 120),Z781,Z781⟩,⟨(R Z1763 u106 106),Z5680,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u18 Z2564 18),(R Z7053 u74 74),(R u18 Z2564 18),(R u18 Z2564 18)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 (R u1 Z817 1) 18),Z4889,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨Z2635,(R Z7095 u74 74),Z2635,Z2635⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1079,(R Z5066 u84 84),Z1079,Z1079⟩,⟨Z1943,Z6470,Z1943,Z1943⟩,⟨(R u126 Z2803 126),Z7326,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z452,Z4248,Z452,Z452⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5214 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6782,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u127 Z3246 127),Z7673,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4699 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1637,(R Z5452 u91 91),Z1637,Z1637⟩,⟨(R u127 Z2435 127),Z6927,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z881 18),(R Z4919 u84 84),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1834,Z5845,Z1834,Z1834⟩,⟨(R Z2664 u123 123),(R Z7146 u74 74),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4051 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1126,(R (R Z5096 u84 84) u91 91),Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z6602,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z2865 127),Z7376,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4316 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5289 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6832,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3319,(R Z7735 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4746,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5518 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2488,Z6973,Z2488,Z2488⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4950 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1866 u108 108),Z6022,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7216,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4108,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5131 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z6726,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7474,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z580,Z4444,Z580,Z580⟩,⟨(R Z1499 u125 125),(R (R Z5322 u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2320,Z6873,Z2320,Z2320⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4781 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u42 Z1726 42),Z5601,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 Z2525 57),(R Z7037 u74 74),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3574⟩⟩,⟨⟨⟨Z165,Z3830,Z165,Z165⟩,⟨Z1047,Z5029,Z1047,Z1047⟩,⟨Z1909,Z6226,Z1909,Z1909⟩,⟨Z2757,(R Z7252 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R Z4168 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),(R Z5174 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z6752,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7596 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z631,Z4636,Z631,Z631⟩,⟨Z1581,(R Z5391 u90 90),Z1581,Z1581⟩,⟨(R u62 Z2364 62),(R Z6899 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3425⟩,⟨⟨Z785,(R (R Z4823 u56 56) u120 120),Z785,Z785⟩,⟨Z1768,(R (R Z5690 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2587,(R (R Z7058 u28 28) u74 74),Z2587,Z2587⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4901 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5820 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2642,(R Z7099 u74 74),Z2642,Z2642⟩⟩,⟨⟨Z268,Z3879,Z268,Z268⟩,⟨(R u18 Z1088 18),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1951,Z6510,Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u42 Z459 42),(R Z4271 u90 90),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1358,(R Z5220 u91 91),Z1358,Z1358⟩,⟨(R u42 Z2141 42),(R Z6808 u28 28),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7691 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z681,Z4716,Z681,Z681⟩,⟨Z1642,(R Z5484 u91 91),Z1642,Z1642⟩,⟨(R u107 Z2440 107),(R Z6936 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4929,Z917,Z917⟩,⟨(R u44 Z1838 44),(R (R Z5854 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2670,(R Z7160 u74 74),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),(R Z4059 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5102 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z6666,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2874 u120 120),Z7386,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z548,(R Z4344 u91 91),Z548,Z548⟩,⟨Z1464,(R (R Z5295 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6842 u28 28),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3326,(R Z7752 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4751 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6986,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u18 Z974 18),(R Z4964 u91 91),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1871,Z6051,Z1871,Z1871⟩,⟨Z2722,Z7226,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4127 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z6733 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7581,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4464,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u126 Z1541 126),(R Z5336 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z6885 u74 74),Z2339,Z2339⟩,⟨Z3378,Z7806,Z3378,Z3378⟩⟩,⟨⟨Z769,(R Z4793 u90 90),Z769,Z769⟩,⟨Z1744,Z5636,Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z7042 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3839,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1054,Z5036,Z1054,Z1054⟩,⟨Z1920,Z6318,Z1920,Z1920⟩,⟨(R Z2766 u125 125),Z7294,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨Z2067,Z6758,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7612,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z5401 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,Z3437⟩,⟨⟨Z794,Z4843,Z794,Z794⟩,⟨Z1788,(R (R Z5699 u56 56) u120 120),Z1788,Z1788⟩,⟨(R Z2610 u82 82),(R Z7062 u74 74),(R Z2610 u82 82),(R Z2610 u82 82)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z859 u82 82),(R Z4908 u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u44 Z1826 44),(R (R Z5829 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,(R (R Z7108 u28 28) u74 74),Z2649,Z2649⟩⟩,⟨⟨Z272,(R Z3978 u84 84),Z272,Z272⟩,⟨Z1105,(R (R Z5077 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1960,(R Z6550 u28 28),Z1960,Z1960⟩,⟨Z2838,Z7345,Z2838,Z2838⟩⟩,⟨⟨Z499,(R Z4288 u90 90),Z499,Z499⟩,⟨(R Z1363 u28 28),(R (R Z5255 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2226 107),Z6813,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7705,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4733 u84 84),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1649,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1649,Z1649⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6940,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3752,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z938,Z4935,Z938,Z938⟩,⟨Z1850,(R (R Z5869 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2682,Z7173,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z312 7),Z4067,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R Z5111 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z6713 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R Z7413 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4364 u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1474,Z5301,Z1474,Z1474⟩,⟨(R u44 Z2260 44),Z6857,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3339,(R Z7757 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),(R Z4761 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6995 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u18 Z982 18),Z4985,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1893,(R Z6106 u74 74),Z1893,Z1893⟩,⟨Z2735,Z7233,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4139 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1177,Z1177⟩,⟨Z2030,(R Z6739 u74 74),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7587,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R (R Z4502 u56 56) u120 120),Z609,Z609⟩,⟨Z1554,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6890 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3385⟩,⟨⟨Z774,(R Z4805 u91 91),Z774,Z774⟩,⟨(R Z1759 u106 106),Z5655,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2550 121),(R Z7047 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1064,(R (R Z5044 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R Z2771 u125 125),Z7299,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4191 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6766,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u126 Z3200 126),Z7637,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,(R (R Z4664 u56 56) u120 120),Z651,Z651⟩,⟨Z1606,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R (R Z2426 u43 43) u63 63),Z6919,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3446⟩,⟨⟨Z803,Z4852,Z803,Z803⟩,⟨(R u107 Z1793 107),Z5732,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2616,(R Z7070 u74 74),Z2616,Z2616⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u72 72),Z4883,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u107 Z1805 107),Z5739,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2626,(R Z7075 u74 74),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5058 u84 84) u91 91),Z1075,Z1075⟩,⟨Z1937,Z6427,Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z7321,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z441,Z4231,Z441,Z441⟩,⟨(R u57 Z1248 57),(R Z5201 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z6774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z7654,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z657,(R (R Z4683 u56 56) u120 120),Z657,Z657⟩,⟨Z1633,(R Z5441 u91 91),Z1633,Z1633⟩,⟨(R u107 Z2432 107),Z6924,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z877 18),(R Z4916 u84 84),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1831,(R (R Z5840 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2660 u123 123),(R (R Z7128 u28 28) u74 74),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z294 u72 72),Z4020,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1123 u82 82),(R (R Z5088 u84 84) u91 91),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R Z1971 u110 110),Z6579,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2851 u63 63),(R Z7357 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5265 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6828,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R u126 Z3306 126),Z7720,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4743,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1655,(R Z5501 u91 91),Z1655,Z1655⟩,⟨(R u44 Z2465 44),Z6965,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3506⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3759,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4946 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1860,(R Z5990 u28 28),Z1860,Z1860⟩,⟨Z2700,Z7187,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),Z4091,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5123 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z6719,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7451 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4411 u56 56) u120 120),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R Z1496 u125 125),(R (R Z5316 u90 90) u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2313,Z6867,Z2313,Z2313⟩,⟨Z3355,Z7770,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),Z4772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5581 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z7022,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3569⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨Z1032,Z5005,Z1032,Z1032⟩,⟨Z1900,(R Z6162 u74 74),Z1900,Z1900⟩,⟨Z2749,Z7246,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z340 7),(R Z4160 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1196,Z1196⟩,⟨Z2052,Z6748,Z2052,Z2052⟩,⟨Z3115,(R Z7592 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z625,(R (R Z4544 u56 56) u120 120),Z625,Z625⟩,⟨(R Z1577 u63 63),(R Z5366 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2358 62),(R Z6895 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3415⟩,⟨⟨Z782,Z4815,Z782,Z782⟩,⟨(R Z1764 u106 106),Z5682,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u18 Z2576 18),(R Z7055 u74 74),(R u18 Z2576 18),(R u18 Z2576 18)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u18 (R u1 Z819 1) 18),(R (R Z4891 u56 56) u120 120),(R u18 (R u1 Z819 1) 18),(R u18 (R u1 Z819 1) 18)⟩,⟨Z1819,(R (R Z5750 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2637,(R Z7096 u74 74),Z2637,Z2637⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨Z1080,(R Z5067 u84 84),Z1080,Z1080⟩,⟨Z1945,Z6471,Z1945,Z1945⟩,⟨(R u126 Z2806 126),Z7331,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u42 Z453 42),(R (R Z4256 u90 90) u91 91),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5215 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3247 127),Z7675,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4700 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1638,(R Z5457 u91 91),Z1638,Z1638⟩,⟨(R u127 Z2437 127),Z6931,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z882 18),(R Z4921 u90 90),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u44 Z1835 44),(R (R Z5847 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2665 u123 123),(R Z7147 u74 74),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z298,(R Z4052 u84 84),Z298,Z298⟩,⟨(R Z1127 u82 82),(R (R Z5097 u84 84) u91 91),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z1976 u110 110),Z6622,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z2866 127),Z7377,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4320 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6833,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3321,(R Z7736 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4747,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5529 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z6976,Z2489,Z2489⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u91 91),(R Z4955 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1867,(R Z6030 u74 74),Z1867,Z1867⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7217 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4111 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5132 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z6730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z589,Z4452,Z589,Z589⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6876,Z2332,Z2332⟩,⟨Z3373,Z7786,Z3373,Z3373⟩⟩,⟨⟨Z754,Z4782,Z754,Z754⟩,⟨(R u42 Z1729 42),(R (R Z5629 u56 56) u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2535 121),(R Z7038 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩,⟨⟨⟨Z166,Z3833,Z166,Z166⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨Z1911,Z6234,Z1911,Z1911⟩,⟨Z2758,Z7259,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R Z4172 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2057,Z6753,Z2057,Z2057⟩,⟨(R Z3123 u108 108),Z7599,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z632,(R (R Z4639 u56 56) u120 120),Z632,Z632⟩,⟨Z1582,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1582,Z1582⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z6900 u74 74),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3427⟩,⟨⟨Z788,(R (R Z4835 u56 56) u120 120),Z788,Z788⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨Z2598,(R Z7059 u74 74),Z2598,Z2598⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4904 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1823 44),Z5821,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2643,(R Z7100 u74 74),Z2643,Z2643⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R u18 Z1089 18),(R Z5071 u84 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1953,Z6526,Z1953,Z1953⟩,⟨(R u126 Z2818 126),Z7338,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4272 u90 90),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1359,Z5240,Z1359,Z1359⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6810,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7692 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z686,(R (R Z4722 u56 56) u120 120),Z686,Z686⟩,⟨Z1643,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1643,Z1643⟩,⟨(R u127 Z2441 127),Z6937,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z924,Z4930,Z924,Z924⟩,⟨Z1845,(R (R Z5857 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2675,(R Z7161 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),(R Z4060 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5107 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z6678,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z7387,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1469 u30 30),Z5296,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6846 u28 28),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4752 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5562,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6987,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z4973,Z976,Z976⟩,⟨Z1873,(R Z6063 u28 28),Z1873,Z1873⟩,⟨Z2726,Z7227,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4128 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5140 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z6735 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7582,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4485,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u126 Z1542 126),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6886 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3380,Z7810,Z3380,Z3380⟩⟩,⟨⟨Z770,(R (R (R Z4796 u56 56) u90 90) u120 120),Z770,Z770⟩,⟨Z1750,Z5638,Z1750,Z1750⟩,⟨(R u121 Z2544 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3841,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1056,(R (R Z5039 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1921,Z6330,Z1921,Z1921⟩,⟨(R Z2767 u125 125),Z7295,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2078 u72 72),Z6759,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u62 Z3181 62),Z7618,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z646,Z4660,Z646,Z646⟩,⟨(R u127 Z1594 127),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2403,Z6906,Z2403,Z2403⟩,Z3441⟩,⟨⟨Z796,Z4845,Z796,Z796⟩,⟨(R Z1789 u43 43),(R (R Z5702 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2611 u82 82),(R Z7063 u74 74),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z866 18),(R Z4910 u84 84),(R u18 Z866 18),(R u18 Z866 18)⟩,⟨(R u44 Z1827 44),(R (R Z5832 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2651,(R Z7112 u74 74),Z2651,Z2651⟩⟩,⟨⟨Z290,Z3984,Z290,Z290⟩,⟨Z1106,(R (R Z5080 u84 84) u90 90),Z1106,Z1106⟩,⟨Z1962,(R Z6551 u28 28),Z1962,Z1962⟩,⟨(R (R Z2847 u56 56) u63 63),Z7347,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z505,(R Z4291 u90 90),Z505,Z505⟩,⟨(R Z1364 u28 28),Z5256,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2228 107),Z6816,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7706,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4734,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1650,(R Z5492 u91 91),Z1650,Z1650⟩,⟨Z2454,Z6941,Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,(R Z4939 u90 90),Z940,Z940⟩,⟨Z1851,Z5947,Z1851,Z1851⟩,⟨Z2686,Z7175,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z313 7),Z4068,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z7417,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z557,Z4379,Z557,Z557⟩,⟨Z1484,(R (R Z5304 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u44 (R Z2267 u43 43) 44),Z6858,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨Z3341,(R Z7760 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z739 71),(R Z4762 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6999 u28 28),Z2507,Z2507⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u18 Z983 18),(R (R Z4988 u56 56) u120 120),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1894,(R Z6126 u74 74),Z1894,Z1894⟩,⟨Z2740,Z7237,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),(R Z4140 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨Z2031,(R Z6740 u74 74),Z2031,Z2031⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R (R Z4504 u56 56) u120 120),Z615,Z615⟩,⟨Z1556,(R Z5356 u90 90),Z1556,Z1556⟩,⟨(R Z2347 u125 125),(R (R Z6891 u28 28) u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3386⟩,⟨⟨Z777,(R Z4806 u91 91),Z777,Z777⟩,⟨(R Z1760 u106 106),Z5656,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2551 121),(R Z7048 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z5045,Z1067,Z1067⟩,⟨Z1925,(R Z6410 u28 28),Z1925,Z1925⟩,⟨Z2772,Z7300,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z428 65),Z4199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5193 u90 90) u91 91),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6767,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u126 Z3201 126),Z7638,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,Z4674,Z652,Z652⟩,⟨Z1614,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R (R Z2427 u43 43) u63 63),Z6920,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3447⟩,⟨⟨(R Z805 u72 72),Z4853,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨(R u107 Z1796 107),Z5733,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2619,(R Z7071 u74 74),Z2619,Z2619⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35246 ok35246)
